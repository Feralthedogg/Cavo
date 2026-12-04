import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest

RUNNER = Path(__file__).with_name("bounded.py")
ROOT = RUNNER.resolve().parents[2]


@unittest.skipUnless(os.name == "posix", "native qualification uses POSIX process groups")
class BoundedTests(unittest.TestCase):
    def invoke(self, source: str, seconds: str = "2") -> subprocess.CompletedProcess:
        return subprocess.run(
            [sys.executable, "-B", str(RUNNER), "--seconds", seconds,
             "--", sys.executable, "-B", "-c", source],
            capture_output=True, text=True, timeout=8,
        )

    def test_preserves_success_and_failure(self) -> None:
        self.assertEqual(self.invoke("print('ok')").stdout, "ok\n")
        self.assertEqual(self.invoke("raise SystemExit(37)").returncode, 37)
        self.assertEqual(self.invoke("pass").returncode, 0)

    def test_timeout_is_a_failure(self) -> None:
        result = self.invoke("import time; time.sleep(60)", ".1")
        self.assertEqual(result.returncode, 124)
        self.assertIn("timed out", result.stderr)

    def test_signal_exit_is_not_success(self) -> None:
        result = self.invoke("import os,signal; os.kill(os.getpid(),signal.SIGTERM)")
        self.assertEqual(result.returncode, 128 + signal.SIGTERM)

    def test_invalid_timeouts_do_not_start_the_command(self) -> None:
        for seconds in ["0", "-1", "nan", "inf"]:
            result = self.invoke("print('must not execute')", seconds)
            self.assertEqual(result.returncode, 2)
            self.assertEqual(result.stdout, "")

    def test_timeout_and_success_reap_orphaned_descendants(self) -> None:
        for exit_early in [False, True]:
            with tempfile.TemporaryDirectory(dir=ROOT / "target") as directory:
                marker = Path(directory) / "escaped"
                descendant = f"import time,pathlib; time.sleep(.6); pathlib.Path({str(marker)!r}).touch()"
                source = (f"import subprocess,sys,time; subprocess.Popen([sys.executable,'-c',{descendant!r}]); "
                          + ("pass" if exit_early else "time.sleep(60)"))
                result = self.invoke(source, ".2")
                self.assertEqual(result.returncode, 0 if exit_early else 124)
                time.sleep(.8)
                self.assertFalse(marker.exists(), "an orphan escaped the process group")

    def test_cancellation_terminates_the_command_group(self) -> None:
        with tempfile.TemporaryDirectory(dir=ROOT / "target") as directory:
            ready = Path(directory) / "ready"
            source = f"import pathlib,time; pathlib.Path({str(ready)!r}).touch(); time.sleep(60)"
            command = [sys.executable, "-B", str(RUNNER), "--seconds", "5", "--",
                       sys.executable, "-B", "-c", source]
            child = subprocess.Popen(command, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            try:
                until = time.monotonic() + 3
                while not ready.exists() and time.monotonic() < until:
                    time.sleep(.01)
                self.assertTrue(ready.exists(), "command never started")
                child.terminate()
                self.assertEqual(child.wait(timeout=3), 130)
            finally:
                if child.poll() is None:
                    child.kill()
                child.wait(timeout=3)


if __name__ == "__main__":
    unittest.main()
