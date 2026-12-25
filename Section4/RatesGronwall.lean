import CoulombR3.Section4.RatesError
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section4.Rates
open Section1 Section2 Section2.Sync Section2.Particles Section3
open Section3.Diagonal Section3.Orbit Section3.Coordinates
open Section3.FirstEquality Section3.Specification Section3.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {n i j g k b K M₀ r₀ : ℕ} {a T A B₀ b₀ D Z ε η θ d δ δ' ν α β γ c C lam τ : ℝ}
    {B : ExtendedBackground} {U : Pins.Calibration} {r : Coordinates.Range}
    {P : GroupSystem n} {y : State n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  firstRank Sync.size

open SimpleGraph Stop
variable {f : Sym2 (Fin n) → LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {v : Sym2 (Fin n) → ℝ} {u : Fin n → Fin n → ℝ}
    {M L N : ℝ} {m : ℕ} {w : Sym2 (Fin n) → Fin m → ℝ}

variable {t s : ℝ} {i₀ j₀ : Fin n}


lemma by_impulse {J : Finset (Fin n)}
    (h : IsOrbit B y B.T P) (i : Fin n) (hi : i ∉ J) (n3 : 3 ≤ n)
    (cg : 0 ≤ C) (dp : 0 ≤ D) (l : 0 ≤ L)
    (rem : ∀ t ∈ Icc 0 B.T, ‖bulkRemainderIntegral B.toVlasovBackground P i J t‖ ≤
      C * bulkRho n γ t) (small : ∀ t ∈ Icc 0 B.T, C * bulkRho n γ t ≤ L)
    (imp : ∀ t ∈ Icc 0 B.T, (∑ j ∈ J, P.I_int i j (Icc 0 t)) ≤ D) :
    ∀ t ∈ Icc 0 B.T, atTime B y i t ≤ gronwall B * (L + D) := by
  have lg := one_lt_log_of_three_le (show (3:ℝ) ≤ n by exact_mod_cast n3)
  have mh : probeH n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos lg.le (by norm_num)
  have b := B.hL0
  let K := 1+B.L0*Real.exp B.L0
  have kp : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have pq := show 0 ≤ K from zero_le_one.trans kp
  have md : L+D ≤ K*(L+D) := le_mul_of_one_le_left (by positivity) kp
  have q (t : ℝ) (ht : t ∈ Icc 0 B.T) :=
    (norm_integral_bulkPairForce_sum_le h i J hi ht.1 ht.2).trans (imp t ht)
  have x (u : ℝ) (hu : u ∈ Icc 0 B.T) :
      ‖P.x i u - (trial B n).Y i u y‖ ≤ K*(L+D) := by
    apply (bulk_shift_bound_of_remainder_and_impulse h i J hi (by omega) B.hT.le
      le_rfl B.hT_le_one cg dp rem q u hu).trans
    apply mul_le_mul_of_nonneg_left _ pq
    refine add_le_add_left ?_ _
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right cg mh)
      (show 0 ≤ bulkRho n γ u by unfold bulkRho; positivity)) (small u hu)
  intro t ht
  have a : ‖bulkRemainderIntegral B.toVlasovBackground P i ∅ t‖ ≤ K*(L+D) := by
    rw [bulkRemainderIntegral_eq_add_of_subset h i (Finset.empty_subset J) hi ht]
    simp only [Finset.notMem_empty,not_false_eq_true,Finset.filter_true]
    exact (norm_add_le _ _).trans ((add_le_add ((rem t ht).trans (small t ht)) (q t ht)).trans md)
  have v := fan_nonexceptional_velocity h i ht (by positivity)
    (fun u hu => x u ⟨hu.1,hu.2.trans ht.2⟩) a
  unfold atTime
  rw [realized h ht, residual_eq h i ht]
  apply le_trans (add_le_add (add_le_add (x t ht) v) a)
  unfold gronwall K
  exact le_of_eq (by ring)

lemma error_bound (h : ∀ t ∈ Icc 0 B.T, atTime B y i₀ t ≤ C) :
    (∀ t ∈ Icc 0 B.T, atTime B y i₀ t ≤ error B y i₀) ∧
    error B y i₀ ≤ C := by
  have a : ∀ x ∈ atTime B y i₀ '' Icc 0 B.T, x ≤ C := by
    rintro _ ⟨t,h',rfl⟩
    exact h t h'
  exact ⟨fun t ht => le_csSup ⟨C,a⟩ ⟨t,ht,rfl⟩,csSup_le
    ((nonempty_Icc.mpr B.hT.le).image _) a⟩

end
end CoulombR3.Section4.Rates
