# Coulomb_R3 Chapter 1 (Section 1) formalization status

Source: `Coulomb_R3_readable.tex`, Section 1 (`sec:part1`).

## Status: COMPLETE (zero `sorry`s, standard axioms only)

All subsections 1.1–1.5 are completely formalized, imported by `CoulombR3.lean`, and verified by `lake build CoulombR3`:

- **1.1 (Occupation times)**: `Defs.lean`, `Calculus.lean`, `Virial.lean`, `Occupation.lean`
  (`proposition_1_1`, `proposition_1_1_unperturbed`).
- **1.2 (Weights, secant, first moment)**: `Weights.lean` (`lemma_1_2`),
  `Secant.lean` (`trace_bounds`, `lemma_1_3`), `FirstMoment.lean`
  (`integral_gronwall`, `first_moment_estimate_forward`, `first_moment_estimate_backward`).
- **1.3 (Probe concentration and uniform probe bounds)**: `Probe.lean`, `ProbeSystem.lean`,
  `ProbeSingle.lean`, `ProbeMeasurable.lean`, `ProbeGrid.lean`, `ProbeGeometry.lean`,
  `ProbeAcceleration.lean`, `RadialIntegral.lean`, `ProbeFubini.lean`,
  `ProbeConcentration.lean` (`probeConcentration`), `ProbeProof.lean`
  (`probe_window_transfer`, `proposition_1_3`).
- **1.4 (Bulk comparison on prefixes)**: `Bulk.lean`, `BulkCombinatorics.lean`,
  `BulkInitialSeparation.lean` (`proposition_bulk_initial_separation`),
  `BulkProof.lean` (`proposition_bulk`, `proposition_bulk_proof`).
- **1.5 (Polynomial net bound)**: `Net.lean` (`net_cover_strong`), `GroupRelabel.lean`,
  `NetAllClasses.lean` (`net_cover_all_classes`, `net_cover_all_classes_le`),
  `NetCorollary.lean` (`lemma_1_5_net`).
- **Shared infrastructure**: `Prob/Bernstein.lean`, `GroupOps.lean`, `Characteristic.lean`,
  `SystemWeights.lean`, `TestGroupRestrict.lean`, `TimeGrid.lean`.

## Build
```
cd /Users/hezhengnx126.com/Documents/atg
lake build CoulombR3
```
