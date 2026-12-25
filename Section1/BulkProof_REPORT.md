# BulkProof.lean — status report (Step 2 complete)

File: `CoulombR3/Section1/BulkProof.lean` (mirror; not copied into `atg`).

Typecheck: from `/Users/hezhengnx126.com/Documents/atg`:

```
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
  /Users/hezhengnx126.com/Documents/deepseek-harness/default-workspace/atg-work/CoulombR3/Section1/BulkProof.lean
```

Result: succeeds.  Exactly one `sorry`, in `proposition_bulk_proof` (line 4546).
Only linter warnings otherwise.

Imports: `CoulombR3.Section1.Bulk`, `CoulombR3.Section1.BulkCombinatorics`,
`CoulombR3.Section1.GroupRelabel`, `CoulombR3.Section1.ProbeMeasurable`.

## Proved

### Step 1 / combinatorics
- `erase_union_mem_admissible`: admissibility of `U.erase i` for unions of one or two
  strong components, given the component-size bound.
- `card_strongSet_le`, `card_rowTwoHeavy_le`: the `O(L)` and `O(L⁵)` exceptional lists.

### Remainder algebra and regularity
- `bulkRemainderIntegrand_eq_add_of_subset`,
  `bulkRemainderIntegral_eq_add_of_subset`,
  `bulkRemainderIntegral_sub_eq`,
  `norm_bulkRemainderIntegral_le_integral_norm`,
  `continuousOn_bulkRemainderIntegral`.
- Continuity/integrability of pair forces, `B.E` along `P` and along sample
  characteristics, and `bulkRemainderIntegrand`.

### Weights and monotonicity
- `GroupSystem.qScale_continuousOn`,
  `GroupSystem.I_int_blockTrunc_le`,
  `GroupSystem.I_int_Icc_le_J`,
  `GroupSystem.W_int_blockTrunc_le`.
- `GroupSystem.totalWeight_le_of_agree`: if two groups agree on x/v on the shorter
  time interval, then `totalWeight` is monotone in the time horizon.  This is used to
  bound prefix test-group weights by the physical weights `bulkWeight P`.

### Step 2
- `formsBulkTestGroupOn_prefix_of_remainderBound`: the prefix test-group construction
  (arbitrary strong graph `G` fixed at time `s`, any prefix `s' ≤ s`).  The special
  case `s' = s` is `formsBulkTestGroupOn_of_remainderBound`.
- Exact shift identities:
  - `physical_x_sub_background_eq`
  - `physical_x_sub_background_sub`
  - `physical_v_sub_background_eq`
  - `force_sum_sub_EY_eq`
  - `physical_v_sub_eq`
- Gronwall/shift machinery:
  - `gronwall_shift_bound`
  - `bulk_shift_bound_of_remainder_and_impulse`: conditional shift estimate from a
    remainder bound and a strong-impulse bound.
- Strong impulse via trace bounds:
  - `exists_bulkStrongImpulseBound`: for every `j`, the accumulated strong force is
    bounded by `C √(A₀ L W_j / N)`, where `W_j = bulkWeight P B.T A₀ j (kmax j)` for a
    maximizer `kmax`.
  - `isBulkAdmissible_bulkStrongNeighbors`.
  - `exists_pairTraceBound`: a uniform pairwise trace bound
    `I_ij([0,t]) ≤ C √(A₀ L w_ij / N)` for every distinct pair, used in Step 3.
- **Step 2 conclusion**:
  - `bulk_shift_estimate`: combines the above and yields
    `|X_j(t) - Y_j(t)| ≤ (1 + L₀ e^{L₀}) (C₁ L √h · h ρ(t) + C_shift √(A₀ L W_j / N))`.
  - `bulk_shift_estimate_indicator`: refined version with the paper's indicator
    `1_{W_j > N^β}` in the `Δ_j` term; it assumes `G` is contained in the strong graph
    so that the strong-neighbour set is empty when `W_j ≤ N^β`.

### Step 3 preparation
- `exists_probeMember_of_remainderBound`: the prefix test group on
  `[0, σ]` is a probe member at scale `R` once
  `C₁ L √h ρ(σ) ≤ R L²`.
- `exists_dyadicScale_between`: for large `N` (condition
  `1/probeH N + log 2 ≤ γ log N`) there is a listed dyadic scale
  `R ∈ [ρ(σ), 2ρ(σ)]`.
- `bulkExceptionalSet` and `card_bulkExceptionalSet_le`: the full exceptional set
  (hit set `H`, `A ∪ {i}`, the `w_ij ≥ 1` list, and the `(eq:row2)` heavy list) has
  cardinality at most
  `#H + #A + 1 + exp(2C*)L + K₀ exp(2C*)L⁵`.
- `norm_probeFieldIntegral_le`: `‖∫_{J'∩{r≥d}} K‖ ≤ ∫_{J'∩{r≥d}} r^{-2}`.
- `measurableSet_probeSingleDomain`,
  `integrableOn_inv_probeR_singleDomain`,
  `probeSingularIntegral_le_singleBound`: the singular integral over `J'` is at most the
  single-characteristic integral over the full prefix.
- `bulk_sample_S_bound`: the sample average over a finite exceptional set `H` is
  bounded by `Ccard * Csingle * R * L * h` from `(eq:single)` and the cardinal bound.
- `sum_trace_bound`: finite-sum trace estimate
  `∑ I_j ≤ Ct √(A₀ L / N) (√(#T · ∑ min(1,w_j)) + (∑ min(1,w_j)) N^{β/2})`
  for `I_j ≤ Ct √(A₀ L w_j / N)`.
- `GroupSystem.I_int_mono_of_subset` and `integrableOn_inv_bulkR_Icc`: monotonicity of
  `I_int` and the needed integrability on `Icc 0 s'`.
- `bulk_true_forces_S_bound`: the true-force bound over `S \ (A ∪ {i})` in the
  finite-sum form from `sum_trace_bound`, using pairwise trace bounds, admissibility,
  and the row-weight structure.
- `bulk_strongTerm_absorption`: for large `N`, the strong-weight term
  `Ct √(A₀ L/N) (e^{2C*} L N^{β/2})` is at most `C R L √h` for all
  `R ≥ N^{-1/2+γ}`, with an explicit `N₀` from the log-power lemma.
- `exists_pairTraceInvBound`: pairwise inverse trace bound
  `(P.r i j t)⁻¹ ≤ Cinv √(A₀ N L w_ij)`.
- `cutoff_ratio_of_shift`: pure metric lemma showing that the shift bound
  `s ≤ g₀ + ε r`, `q ≥ 10R`, `g₀ ≤ R`, `ε ≤ 1/4`, and the triangle inequalities imply
  `q/2 ≤ r ≤ 2q`; this is the algebraic core of the off-`S` cutoff comparison.
- `delta_le_eps_r`: from the inverse trace bound and `w*W ≤ L⁻⁴`, the indicator
  correction satisfies `Cshift √(A₀ L W/N) ≤ (Cshift Cinv A₀/L) r`.
- `cutoff_ratio_of_shift_indicator`: packages the cutoff comparison for the actual
  indicator shift bound, reducing the remaining large-N checks to `g₀≤R` and `ε≤1/4`.
- `GroupSystem.continuousOn_W_integrand`, `GroupSystem.D_int_le_W_int_Icc`,
  `GroupSystem.W_int_le_log_totalWeight_Icc`, `GroupSystem.W_int_mono_Icc`.
- `bulk_D_int_le_bulkWeight`: for a physical `P` and `Icc a b ⊆ [0,s]`,
  `P.D_int i j (Icc a b) ≤ A₀ L bulkWeight P B.T A₀ i j`.
- `secantKernel_le_ratio`: if `r ≥ q/2`, then
  `secantKernel 2 N r q ≤ 12/(N q³)`.
- `norm_setIntegral_le_of_pointwise`: the generic norm/integral comparison
  `‖∫_J f‖ ≤ ∫_J g` from `‖f‖≤g`.
- `secant_pointwise_le`: if `‖y'‖/2≤‖y‖` and `‖y-y'‖≤g₀`, then
  `‖N⁻¹•(K(y)-K(y'))‖ ≤ 12g₀/(N‖y'‖³)`.
- `sqrt_div_le_of_rpow_lt`: if `N^β<W` then
  `√(W/N) ≤ W N^{-(1+β)/2}`.
- `offS_secant_sum_bound`: the finite-sum summation step for the off-S secant
  estimate, taking the per-j integral bound and the ν=3/row2 sums as hypotheses.
- `secant_single_integral_le`: per-j integral bound
  ```
  ‖∫_{J'} N⁻¹•(K(Xi-Xj)-K(Xi-Y))‖
    ≤ 12 G0 (C1 L √h h R + Δ) (N⁻¹ ∫_{J'} ‖Xi-Y‖⁻³)
  ```
  from the cutoff `‖Xi-Y‖/2≤‖Xi-Xj‖`, the indicator shift bound, and the
  integrability of the two functions on `J'`.
- `bulk_offS_secant_bound`: the off-S secant estimate, instantiated with the
  per-j integral and the summation lemma, conditional only on the per-j
  integrability/cutoff/shift facts and the ν=3 and row2 sums.

### Step 4
- `geometric_bootstrap`,
- `bulkLocalRemainderBound` (definition of the Step-3 short-interval bound),
- `bulkRemainderBound_of_local`: local bound ⇒ global bound with constant
  `C₂ / (1 - e⁻¹)`,
- `bulkRho_nonneg`, `bulkRho_le_of_le`, `integral_bulkRho_le`.

## Remaining gaps

1. **Step 3 short-interval estimate** (the main remaining analytic work): prove
   `bulkLocalRemainderBound B P s β A₀ γ C₂` from `probeGood`, the tree/arm row bounds,
   `probeSingleBounds` (`(eq:single)`), `probeWindowBounds` (`(eq:count)`,
   `(eq:abs)` for `ν = 2,3`, `(eq:signed)`), and `bulk_shift_estimate`.
   The file now supplies the probe membership, dyadic scale, exceptional-set cardinal
   bound, the pairwise trace bound, the sample-average exceptional-set bound, and the
   shift estimate.  The precise remaining Lean lemmas are:
   - (a) the true-force bound over `S \ (A ∪ {i})`
     `‖∑_{j∈S\(A∪{i})} ∫_{J'} F_ij‖ ≤ C R L √h`, using the pairwise trace bound,
     the row bound `(eq:row)`, and Cauchy-Schwarz;
     the finite-sum step is now `bulk_true_forces_S_bound`, and the strong-weight
     absorption is `bulk_strongTerm_absorption`; what remains is substituting the row
     bound and the absorption into the finite-sum estimate to get `C R L √h`;
   - (b) the off-exceptional secant estimate
     `‖∑_{j∉S} ∫_{J'} (F_ij - N⁻¹K(X_i-Y_j))‖ ≤ o(R)Lh + C L^{5/2}N^{-(1+β)/2}`,
     using `bulk_shift_estimate_indicator`, the pointwise secant inequality,
     `(eq:abs)` with `ν = 3`, and `(eq:row2)`.
     The inverse trace bound `exists_pairTraceInvBound`, the algebra
     `delta_le_eps_r`, and the cutoff comparison `cutoff_ratio_of_shift_indicator`
     are now proved; the only remaining large-N checks for the cutoff are
     `g₀≤R` and `ε≤1/4`.  The `D_int` bound `bulk_D_int_le_bulkWeight` and the
     pointwise kernel bound `secantKernel_le_ratio` are also proved.  What remains is
     proving the hypotheses of `bulk_offS_secant_bound`: per-j integrability,
     the ν=3 `(eq:abs)` sum, `I_j≤8D_int`, the row2 sum, and the large-N cutoff
     checks.  The instantiated off-S estimate itself is now
     `bulk_offS_secant_bound`.
   The algebraic splitting of the remainder integral over `j ∈ S` and `j ∉ S` and the
   final combination of these bounds are also still to be written.
2. **True bounds**: derive `∀ i, bulkTrueBounds P s i C` from the global remainder
   bound, `(eq:abs)` (`ν = 2`), and the strong impulses.
3. **Final assembly**: choose the constants and `N₀` (including the asymptotic
   conditions `1/probeH N + log 2 ≤ γ log N`, `C₁ L √h ρ(T) ≤ N^{-1/3}`, and the
   absorption of `O(L⁵)` into `N R² h`), and fill the single `sorry` in
   `proposition_bulk_proof`.  The main theorem statement is already copied from
   `Bulk.lean` and typechecks.

## Notes on the interfaces

- `formsBulkTestGroupOn_prefix_of_remainderBound` takes an arbitrary graph `G` so that
  Step 2 can be applied on a bootstrap prefix `[0,s']` while the strong graph remains
  the one fixed at time `s`.
- `GroupSystem.totalWeight_le_of_agree` only assumes pointwise agreement of `x` and
  `v` on `[0,S₁.t₁]`, which is exactly what `FormsBulkTestGroupOn` provides.
- The strong impulse theorem uses `trace_bounds` from `Secant.lean` and the row bounds
  from `BulkCombinatorics.lean`; it returns an existential constant `Cimp` and a bound
  for every `j` simultaneously.
