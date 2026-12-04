"""Bound POSIX qualification commands, terminate descendants and reap the launcher."""

import argparse
import math
import os
import signal
import subprocess
import sys


def terminate_group(child: subprocess.Popen) -> None:
    # Also clean descendants when their launcher has already exited successfully.
    try:
        os.killpg(child.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    child.wait(timeout=5)


def run(command: list[str], seconds: float) -> int:
    if os.name != "posix":
        raise RuntimeError("bounded native qualification requires POSIX process groups")
    child = subprocess.Popen(command, start_new_session=True)
    try:
        status = child.wait(timeout=seconds)
        return status if status >= 0 else 128 - status
    except subprocess.TimeoutExpired:
        print(f"qualification timed out after {seconds:g}s: {command[0]}", file=sys.stderr)
        return 124
    except KeyboardInterrupt:
        print("qualification interrupted; terminating its process group", file=sys.stderr)
        return 130
    finally:
        terminate_group(child)


def interrupted(_signal: int, _frame: object) -> None:
    raise KeyboardInterrupt


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seconds", type=float, required=True)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not math.isfinite(args.seconds) or args.seconds <= 0 or not command:
        parser.error("provide a finite positive timeout and a command after --")
    signal.signal(signal.SIGTERM, interrupted)
    return run(command, args.seconds)


if __name__ == "__main__":
    sys.exit(main())
