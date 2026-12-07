"""Verify the finite calculations in PROOF57.md. Python standard library only."""
from pathlib import Path
import os
import subprocess
import sys
import time


def common():
    from verify import check_moments, check_delta_128_arithmetic, check_frame_arithmetic
    from joint_weights import integral_candidates

    check_moments()
    check_delta_128_arithmetic()
    check_frame_arithmetic()
    rows = list(integral_candidates(144, (2,), 11, 13))
    assert rows == [((71, 140, 15, 3, 1, 0, 25, 0, 0, 0, 0, 0), 13, (2,))]
    print("Length-57 identities, radical checks and the delta=144 endpoint passed.")


def main():
    root = Path(__file__).resolve().parent
    tasks = [
        ("verify_all.py", "--common"),
        ("seven_columns.py", "--exact"),
        ("checks2/weight48.py",), ("checks2/weight46.py",), ("checks2/dual_cost.py",),
        ("checks3/verify3.py",),
        ("checks4/verify4.py",), ("checks4/check_moments.py",),
        ("checks4/five_derivative.py",), ("checks4/pentagon.py",),
        ("checks4/elliptic_zero.py",), ("checks5/verify5.py",), ("construction.py",),
    ]
    start = time.perf_counter()
    for script, *args in tasks:
        if script == "verify_all.py":
            print("In verify.py, proof.md Section 17 corresponds to PROOF57.md Section 2.", flush=True)
        if script == "checks5/verify5.py":
            print("check_identities.py uses round5 numbering. In PROOF57.md, Section 5 becomes Section 9, "
                  "Section 13 becomes Section 12, equation (18), and Sections 14, 17-25 and (7) "
                  "correspond to Section 13, equation (19), and the fixed models in Sections 14-17.", flush=True)
        print("Checking", script, *args, flush=True)
        subprocess.run([sys.executable, "-B", "-X", "utf8", str(root / script), *args],
                       cwd=root, env={**os.environ, "PYTHONOPTIMIZE": "0"},
                       check=True, timeout=600)
    print(f"All length-57 checks passed in {time.perf_counter()-start:.3f} s.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--common"]:
        if not __debug__:
            raise RuntimeError("The common checks require enabled assertions")
        common()
    else:
        main()
