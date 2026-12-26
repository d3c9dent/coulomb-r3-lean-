# CoulombR3

A Lean 4 formalization of the mean-field limit for the three-dimensional repulsive Coulomb system.

The main result is [`CoulombR3.mean_field_limit`](CoulombR3/Section4/MainTheorem.lean#L62).
It assumes a smooth, compactly supported, nonnegative initial density of mass one and uses independent, identically distributed initial data. On a positive time window it gives rates for (0 < ε < 1/12), moment limits for (1 ≤ p < 3), and path limits for each fixed positive number of labels.

## Build

Install [elan](https://github.com/leanprover/elan) and Git. The first run needs network access. Run these commands from a terminal with Lean and Lake on your PATH.

```sh
git clone https://github.com/d3c9dent/coulomb-r3-lean-.git
cd coulomb-r3-lean-
lake exe cache get
lake build
lake env lean audit/AuditCoulombOnly.lean
```

[Lean](lean-toolchain) is pinned to 4.37.0-rc2. [Lake](lakefile.toml) pins Mathlib to `9f5e3ee2890d150b4b0cd169c90365256c03287b`. Keep [the lockfile](lake-manifest.json) unchanged to reproduce this version. The cache covers dependencies. Lake builds the project modules from source.

## Verify

For a complete check, run the following command in a fresh clone **before** opening it in a Lean editor or running Lake. It requires Python 3.9 or later and uses only the standard library.

```sh
python3 scripts/verify.py --fresh
```

If `.lake` already exists, omit `--fresh`. The script checks the input hashes, import graph, dependency revisions and search paths, builds the library, audits the axioms, checks the expanded theorem statement and runs kernel replay. It writes logs and a summary under `verification/`. Expect a final status of `PASS`. The [root module](CoulombR3.lean) imports the library from [Sections 1–4](CoulombR3/).

For an offline check of the pinned files and import graph alone, run `python3 scripts/verify.py --sources-only`. This does not invoke Lean. The [hashes](inputs.sha256) identify the published inputs and will change if you edit the sources.

## Verification record

A clean build of the same Lean sources, audit scripts and pinned configuration checked 1,807 project modules and audited 26,435 declarations. The reported axioms were `propext`, `Classical.choice` and `Quot.sound`. Kernel replay checked 26,400 declarations and skipped 35 execution helpers. No theorem or dependency of the main theorem was skipped.

The [expanded statement](audit/CheckStatement.lean) lets readers inspect the hypotheses and conclusions separately. Lean checks the formal statements. Assessing their correspondence with an informal mathematical argument requires separate review.
