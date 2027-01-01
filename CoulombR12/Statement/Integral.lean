import CoulombR12.Statement.Coordinates

/-! The integrals in (M) and (W), in the manuscript's order. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Statement
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Background Picard Returns
open scoped Interval RealInnerProductSpace
variable {T R d k r : ℝ}

abbrev Flow := ℝ → ℝ → PhasePoint → PhasePoint

/-- The integral displayed in (W). In Ψ s t the launch time is s. -/
def integralW (T : ℝ) (Ψ : Flow) (Γ : PhasePoint → ℝ) (R d k r : ℝ) :=
  ∫ st in Ω T d, ∫ p in balls R,
    if ‖(Ψ st.1 st.2 (p.1,p.2.1)).1 - (Ψ st.1 st.2 (p.1,p.2.2)).1‖ ≤ r then
      (Γ (Ψ st.1 0 (p.1,p.2.1)) * Γ (Ψ st.1 0 (p.1,p.2.2))) ^ k
    else 0

theorem omega_meas (T d : ℝ) : MeasurableSet (Ω T d) := by
  change MeasurableSet ((Prod.fst ⁻¹' Icc 0 T) ∩ ((Prod.snd ⁻¹' Icc 0 T) ∩
    {st : Dates | d ≤ |st.2-st.1|}))
  exact (measurable_fst measurableSet_Icc).inter ((measurable_snd measurableSet_Icc).inter
    (measurableSet_le measurable_const (by fun_prop)))

/-- Fubini is applied to a measurable function bounded by one on a finite
measure set. Equality in distance is included, even on a level set of
positive measure. -/
theorem weighted_eq (P : Density T) (W : Weights) (hk : 0 ≤ k) (R d r : ℝ) :
    weighted W P R d k r = integralW T P.move W.Γ R d k r := by
  let μ : Measure Dates := volume.restrict (Ω T d)
  let ν : Measure Triple := volume.restrict (balls R)
  let g := (hit P r).indicator (pairWeight W P k)
  have m := (hit_closed P r).measurableSet
  have h := arrange_tests T R d
  have j : Integrable (g ∘ arrange) (μ.prod ν) :=
    (h.integrable_comp_emb arrange.measurableEmbedding).mpr ((weight_integrable W P hk R d).indicator m)
  rw [weighted,←integral_indicator m,← h.integral_comp arrange.measurableEmbedding g]
  change (∫ z, (g ∘ arrange) z ∂μ.prod ν) = _
  rw [integral_prod _ j]
  apply integral_congr_ae
  filter_upwards with st
  apply integral_congr_ae
  filter_upwards with p
  change (if dist (P.move st.1 st.2 (p.1,p.2.1)).1 (P.move st.1 st.2 (p.1,p.2.2)).1 ≤ r then
    (W.Γ (P.move st.1 0 (p.1,p.2.1)) * W.Γ (P.move st.1 0 (p.1,p.2.2))) ^ k else 0) = _
  rw [dist_eq_norm]

theorem mass_iff {f₀ : PhasePoint → ℝ} (W : Weights) (c : Continuous f₀) :
    massCondition W (phaseDensity f₀) ↔
    ∀ A : ℝ, 0 < A →
      (∫⁻ z, ENNReal.ofReal (f₀ z) * (ENNReal.ofReal (W.θ z)) ^ (-A)) < ⊤ := by
  unfold massCondition phaseDensity
  refine forall_congr' fun A => forall_congr' fun _ => ?_
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _
    c.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  rfl

end
end CoulombR12.Statement
