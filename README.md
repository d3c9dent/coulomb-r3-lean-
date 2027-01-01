# Coulomb mean-field limit in Lean 4

[Release 2 · Coulomb R12](https://github.com/d3c9dent/coulomb-r3-lean-/releases/tag/v2.0.0) formalizes the mean-field limit for the three-dimensional repulsive Coulomb system under weighted return conditions. The dynamics have no force cutoff and the initial law is an independent product.

## Theorem A

Read the [expanded statement](CoulombR12/Manuscript.lean#L24) or inspect the [types and definitions printed by Lean](evidence/Theorem.log). The global almost-sure collision-free assertion precedes the choice of time interval and weights. On any finite classical interval, the limit assumes the initial mass, elastic scattering and weighted return conditions (M, E, W).

The same high-probability event controls the trajectory error, two-sided Wasserstein bounds, speeds, separation and energy errors. The theorem also gives unconditional moment convergence for 1 ≤ p < 3, marginal total variation bounds and convergence of fixed labelled trajectories. The [proof of the normalized weighted estimate](CoulombR12/Convergence/Full.lean#L37) supplies the rate input internally.

The [manuscript index](paper-index.md) and [TSV table](paper-index.tsv) link the mathematical claims to Lean declarations. The index records human review of the correspondence. The kernel checks the formal statements and proofs. The original [R3 theorem](CoulombR3/Section4/MainTheorem.lean#L62) and its 1,807 modules are unchanged from [the previous revision](https://github.com/d3c9dent/coulomb-r3-lean-/tree/28eb53a2cfd3b775905ef0efbb24108e4f95ff5c).

## Build

Install [elan](https://github.com/leanprover/elan) and Git. The toolchain is Lean 4.37.0-rc2. The [lockfile](lake-manifest.json) pins Mathlib and eight other dependencies. The first run needs network access.

```sh
git clone --branch v2.0.0 https://github.com/d3c9dent/coulomb-r3-lean-.git
cd coulomb-r3-lean-
lake exe cache get
lake build CoulombR12
lake env lean audit/Theorem.lean
```

The Lake package retains its name `CoulombR3` for existing dependents. The default target is now `CoulombR12`. Use `lake build CoulombR3` to build just the earlier library.

## Verify

For offline source and import checks, run `python3 scripts/verify_r12.py --sources-only`. For a clean build and all nine Lean audits, use a fresh clone before building the project or opening it in an editor. Python 3.9 or later is required. Allow roughly 50 GiB for the project build in addition to dependencies and caches.

```sh
lake exe cache get
python3 scripts/verify_r12.py
```

The verifier checks [input hashes](r12-inputs.sha256), import reachability, dependency revisions, build coverage, types, axioms and kernel replay. Logs go under `verification/R12/`. The R3-only verifier remains available as `python3 scripts/verify.py --fresh` in a separate fresh clone.

## Verification record

The [standalone verification archive](https://github.com/d3c9dent/coulomb-r3-lean-/releases/download/v2.0.0/CoulombR12-checked.zip) includes the exact verification configuration, full logs, offline proof map and reproduction scripts. Check its [SHA-256](https://github.com/d3c9dent/coulomb-r3-lean-/releases/download/v2.0.0/CoulombR12-checked.zip.sha256) before extraction. In the extracted directory, run `python3 scripts/check.py` to inspect the recorded evidence or `python3 scripts/verify.py` to rebuild and repeat the audits. The archive uses the original verification package name `ColdMeanField`. Its R12 and R3 Lean sources, nine Lean audits, toolchain and dependency revisions match the Git release.

| Check | Recorded result |
|---|---|
| [Clean build and audits](evidence/commands.tsv) | 4,097 R12 and 1,807 R3 modules |
| [Main theorem](evidence/DependencyReplay.log) | 35,196 declarations replayed, zero skipped |
| [All theorem dependencies](evidence/AllTheorems.log) | 43,735 theorems, zero unsafe or partial dependencies |
| [Full replay](evidence/ReplayAll.log) | 59,639 declarations including 51 compiler helpers, zero skipped |
| [Axioms](evidence/Axioms.log) | Only `propext`, `Classical.choice` and `Quot.sound` |

[Summary](evidence/summary.json) · [Kernel replay code](audit/ReplayAll.lean) · [Import comparison](audit/CompareImports.lean)

The isolated main import and the full library have identical dependency types. One existing R3 theorem has [two proofs](evidence/ImportDiagnosis.txt) selected by import order. Both were checked independently by the kernel.
