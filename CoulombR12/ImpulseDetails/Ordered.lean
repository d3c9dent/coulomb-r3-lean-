import CoulombR12.ImpulseDetails.Variation

/-! The two ordered-integral estimates for all measurable sets and arbitrary powers ν ≥ 2, with explicit constants. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ImpulseDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {k k₀ : ℕ} {S : GroupSystem k} {P : TestGroup k}
  {a b d t r s u c Y g U M C L G A E Q : ℝ}
  {i j : Fin k} {B : Set ℝ}

/-- One measurable function on B suffices. No regularity off B and
no lower bound away from zero except in the first integral. -/
theorem ordered {r : ℝ → ℝ} (m : MeasurableSet B) (mr : Measurable (B.indicator r))
    (h : ∀ t ∈ B, 0 < r t) (cp : 0 ≤ C) (qp : 0 < Q)
    (v : ∀ p : ℝ, 0 < p → volume (B ∩ {t | r t ≤ p}) ≤ ENNReal.ofReal (C*p/Q)) :
    (∀ d : ℝ, 0 < d → ∀ ν : ℕ, 2 ≤ ν →
      (∫⁻ t in B ∩ {s | d ≤ r s}, ENNReal.ofReal ((r t ^ ν)⁻¹)) ≤
        ENNReal.ofReal (4*C*(d^(ν-1))⁻¹/Q)) ∧
    (∫⁻ t in B, ENNReal.ofReal ((r t ^ 2)⁻¹))^2 ≤
      ENNReal.ofReal (8*C/Q)*(∫⁻ t in B, ENNReal.ofReal ((r t ^ 3)⁻¹)) := by
  let f := B.indicator r
  have pos : ∀ t ∈ B, 0 < f t := by
    intro t ht
    rw [show f t = r t from indicator_of_mem ht r]
    exact h t ht
  have d (p) (hp : 0 < p) : volume (B ∩ {t | f t ≤ p}) ≤ ENNReal.ofReal (C*p/Q) := by
    refine (measure_mono ?_).trans (v p hp)
    exact fun t ht => ⟨ht.1,by change r t ≤ p; rw [← show f t = r t from indicator_of_mem ht.1 r]; exact ht.2⟩
  have eq (ν : ℕ) (U : Set ℝ) (mU : MeasurableSet U) (l : U ⊆ B) :
      (∫⁻ t in U, ENNReal.ofReal ((r t ^ ν)⁻¹)) =
      (∫⁻ t in U, ENNReal.ofReal ((f t ^ ν)⁻¹)) :=
    setLIntegral_congr_fun mU fun t ht => by rw [show f t = r t from indicator_of_mem (l ht) r]
  constructor
  · intro b bp ν v₂
    have u : B ∩ {s | b ≤ r s} = B ∩ {s | b ≤ f s} := by
      ext t
      by_cases ht : t ∈ B <;> simp [ht,f]
    rw [u,eq ν _ (m.inter (measurableSet_le measurable_const mr)) inter_subset_left]
    exact ordered_impulse_lintegral_pow m mr pos cp qp d bp v₂
  rw [eq 2 B m Subset.rfl,eq 3 B m Subset.rfl]
  exact ordered_impulse_lintegral_sq m mr pos cp qp d

theorem integral_to_real (sub : B ⊆ P.J)
    (ij : P.sim i j) (ν : ℕ) :
    ENNReal.ofReal (∫ t in B, (P.r i j t ^ ν)⁻¹) =
      ∫⁻ t in B, ENNReal.ofReal ((P.r i j t ^ ν)⁻¹) := by
  have hc : ContinuousOn (P.r i j) P.J := ((P.hx_cont i).sub (P.hx_cont j)).norm
  have hv : ContinuousOn (fun t => (P.r i j t ^ ν)⁻¹) P.J :=
    (hc.pow ν).inv₀ fun t ht => pow_ne_zero _ (P.hsep i j ij.1 ij.2 t ht).ne'
  have v : IntegrableOn (fun t => (P.r i j t ^ ν)⁻¹) B volume := (hv.integrableOn_compact isCompact_Icc).mono_set sub
  exact ofReal_integral_eq_lintegral_ofReal v (Eventually.of_forall fun t =>
    inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))

end
end CoulombR12.ImpulseDetails
