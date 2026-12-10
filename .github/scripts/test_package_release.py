import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

SCRIPT = Path(__file__).with_name("package-release.py")
SPEC = importlib.util.spec_from_file_location("package_release", SCRIPT)
assert SPEC is not None and SPEC.loader is not None
release = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(release)


class PackageTests(unittest.TestCase):
    def test_host_target_spells_windows_and_intel_macos_consistently(self) -> None:
        for system, machine, expected in [
            ("Windows", "AMD64", "windows-x86_64"),
            ("Darwin", "x86_64", "macos-x86_64"),
            ("Darwin", "arm64", "macos-arm64"),
        ]:
            with (
                self.subTest(system=system, machine=machine),
                patch.object(release.platform, "system", return_value=system),
                patch.object(release.platform, "machine", return_value=machine),
            ):
                self.assertEqual(release.host_target(), expected)

    def test_zip_relocates_executable_and_sibling_sdk(self) -> None:
        scratch = release.ROOT / "target"
        scratch.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=scratch) as directory:
            work = Path(directory)
            compiler = work / "cavoite.exe"
            compiler.write_bytes(b"sample PE")
            bundle = work / "candidate"
            release.stage_compiler(compiler, bundle, windows=True)
            sdk = bundle / "sdk"
            sdk.mkdir()
            (sdk / "cavo-sdk.json").write_bytes(b"{}\n")
            archive = work / "candidate.zip"
            release.write_archive(bundle, archive, windows=True)
            relocated = work / "relocated install"
            release.extract_archive(archive, relocated, windows=True)
            installed = relocated / bundle.name
            self.assertEqual((installed / "bin/cavoite.exe").read_bytes(), compiler.read_bytes())
            self.assertEqual((installed / "sdk/cavo-sdk.json").read_bytes(), b"{}\n")
            self.assertFalse((installed / "libexec").exists())
