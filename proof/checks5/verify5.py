"""Run all exact round-five checks with the standard library and no bytecode writes."""
from pathlib import Path
import os
import subprocess
import sys
import time

TASKS = [
    ("check_identities.py",),
    ("seven_scalar.py",),
    ("fifteen_scalar.py",),
    ("nine_one.py",),
    ("rank36_scalar.py",),
    ("nine_zero.py",),
    ("nine_nonzero.py",),
    ("large_scalar.py",),
    ("large_scalar.py", "13"),
    ("large_scalar.py", "15"),
    ("thirteen_zero.py",),
]


def main():
    directory = Path(__file__).resolve().parent
    environment = {**os.environ, "PYTHONOPTIMIZE": "0"}
    start = time.perf_counter()
    for script, *args in TASKS:
        command = [sys.executable, "-X", "utf8", "-B", str(directory / script), *args]
        before = time.perf_counter()
        subprocess.run(command, check=True, timeout=600, env=environment)
        print("PASS", script, *args, f"{time.perf_counter()-before:.3f}s", flush=True)
    print(f"{len(TASKS)} checks passed in {time.perf_counter()-start:.3f}s")


if __name__ == "__main__":
    main()
