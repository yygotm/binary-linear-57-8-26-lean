# Optimal length of a binary linear code of dimension 8 and minimum distance 26

Lean proves that no binary linear code of length 57 and dimension 8 has minimum distance at least 26. It also verifies a specific binary linear code of length 58, dimension 8 and minimum distance 26. Together these results give $n_2(8,26)=58$, the value established by I. Bouyukliev, D. B. Jaffe and V. Vavrek in [IEEE Trans. Inform. Theory 46(4) (2000), 1539–1544](https://doi.org/10.1109/18.850690). This repository gives an independent proof checked in Lean. **No human expert has yet reviewed this proof.**

## How to check

Open [Verification57.lean](Verification57.lean) and look for `Verification57.noCode57` and `Verification57.leastLength`. Both depend only on three standard Lean axioms (`propext`, `Classical.choice` and `Quot.sound`).

Here $n_2(k,d)$ is the smallest length of a binary linear code of dimension $k$ and minimum distance at least $d$. The nonexistence proof does not rely on exhaustive enumeration of codes, generator matrices, sets of columns, or extensions of subcodes.

## Statements in Lean

```lean
import Verification57

#check Verification57.noCode57
#check Verification57.leastLength
```

[Verification57.lean](Verification57.lean) proves these two statements.

```lean
Binary58.NoCode 57 8 26
IsLeast {n : ℕ | ¬ Binary58.NoCode n 8 26} 58
```

- `NoCode n k d` means that no binary linear code of length `n` and dimension `k` has minimum nonzero weight at least `d`.
- `IsLeast … 58` means that 58 is the shortest length at which such a code exists for dimension 8 and minimum distance at least 26.
- `#print axioms` lists the axioms each theorem ultimately depends on.

The Hamming weight in the definition of `Binary58.NoCode` counts all `n` coordinates.

```lean
¬ ∃ C : Submodule (ZMod 2) (Fin n → ZMod 2),
  Module.finrank (ZMod 2) C = k ∧
    ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x
```

The length-57 proof uses [BinaryD26.lean](BinaryD26.lean), which proves that no binary linear $[55,7,26]$ code exists, even with distance allowed to be larger than 26 (`BinaryD26.no_55_7_26 : Binary58.NoCode 55 7 26`). The length-55 proof follows the weight-by-weight strategy of H. C. A. van Tilborg’s [1979 report (79-WSK-09)](https://pure.tue.nl/ws/portalfiles/portal/1760600/252962.pdf). The Lean development proves the lower bounds on code length needed in dimension 6.

Zero padding gives nonexistence for every shorter length. [Binary57/Control.lean](Binary57/Control.lean) verifies the length-58 witness, including a nonzero word of weight 26.

## Build and check the axioms

Install elan and Git, open this directory and run the following commands.

On Windows, use a short path for this repository to avoid path-length errors when unpacking the Mathlib cache.

```sh
lake exe cache get
lake build
lake env lean -j1 Verification57.lean
```

The toolchain is Lean 4.34.1. The manifest pins Mathlib to `d13f23b723b8a846827a245b89c10fc7d3f11612`. The Lake configuration schedules every module in dependency order, with one Lean process at a time by default and one worker per process. The last command prints the dependencies of both theorems. They are `propext`, `Classical.choice` and `Quot.sound`.

On a 64 GB PC, start with the default single process. The largest observed peak commit for one Lean process in the development build was 19.53 GB. If you have at least 52 GB of free OS commit before building, `lake -K verifyJobs=2 build` permits two module jobs. The required memory can also depend on other running programs.

With the Mathlib cache already present, budget about 19 hours for the default sequential build or about 10–12 hours with two jobs on the machine used for verification. The successful module times in an earlier build total 17.77 hours for the length-57 source, with about 0.73 hours of process time for the length-60 dependency and an estimated 0.19 hours for the 22 length-55 modules. Two-job throughput depends on the import dependencies and memory contention.

For the release verification, I compiled all 2,172 modules from an empty project output directory using the existing Mathlib cache and a separate scheduler that limited launches by memory. The run took 3 hours 27 minutes end to end, using up to 11 single-threaded Lean processes and peaking at 47.17 GB of combined Lean commit. This elapsed time is for the memory-scheduled run. I then checked the two theorem types and their axiom dependencies against those fresh outputs. I did not test a fresh `lake exe cache get` download or a full run of the default `lake build` target. The default single-process behavior follows from the Lake configuration and was not measured.

The Lean sources of the length-60 dependency are included under their original module names, copied from commit `61fd95b7c12e0359b2f3acf9ad221d759f744fa7` of the [length-60 repository](https://github.com/yygotm/binary-linear-60-8-28-lean). I removed the comments and kept the Lean code unchanged.

## Written proof and Python checks

The [proof directory](proof/) contains the English write-up [PROOF57.md](proof/PROOF57.md) and the Python checks with their certificates. These are the files I sent to S. Kurz on 3 December 2026, published with his permission. I normalized their line endings and, in PROOF57.md, changed only the math delimiters so that GitHub renders the formulas. The sent PROOF57.md has SHA-256 `a2dee91b91468a6fb4b3a6e1542b6aa5707a0f86352f79750dea37c43f45b03d`. The written proof cites the lower bound in van Tilborg’s $n_2(7,26)=56$ for the length-55 step, which the Lean development proves in `BinaryD26`. The checks need Python 3.10 or later, use only the standard library and took about 13 seconds on the verification machine. From the repository root run

```sh
python -I -B proof/verify_all.py
```

The expected last line begins with `All length-57 checks passed`. Some script descriptions and checker messages keep section numbers from earlier drafts. PROOF57.md names scripts for many of the finite checks. The verifier also prints cross-references for some older section numbers. NumPy and SciPy are used only by optional modes: regenerating certificates (`--certify`) and exploratory floating-point LPs (`seven_columns.py` without `--exact`, and `joint_weights.py`). The checks above do not use them.

## Acknowledgement and role of AI

I credit S. Kurz's unpublished notes (personal communication) for reductions using the radical and totally singular spaces, the five-point frame and its Walsh description, and the passage to length 60 by changing columns. The notes also motivated testing a weight bound in three branches. The proof derives the bounds it uses. The length-60 argument credits the same notes for divisibility, local moments, the auxiliary code and low-weight cubics.

I am not a specialist in coding theory. GPT developed the proof and wrote the Lean formalization. Claude coordinated the work and reviewed the proof. No human expert has yet reviewed this proof.

Hirotaka Shimizu

## Related

- [Length-60 Lean repository](https://github.com/yygotm/binary-linear-60-8-28-lean).
- S. Kurz, [*Optimal self-orthogonal binary linear codes*, arXiv:2610.39870](https://arxiv.org/abs/2610.39870).
