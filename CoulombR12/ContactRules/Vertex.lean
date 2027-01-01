import CoulombR12.ContactRules.Test

/-! One-contact, squared spatial kernel, and mixed bounds with optional unit-scale velocity tests. Only the latter two estimates use a short interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ContactRules
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2
open scoped Interval
open ProbabilityTheory
variable {B : IntervalBackground} {C p q p' q' s t b D L R lam : ℝ}
  {X V Z U V' U' : ℝ → R3} {J : Set ℝ} {z : PhasePoint}
  {skip left right : Bool} {k n : ℕ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

def single (B : IntervalBackground) (C : ℝ) :=
  B.Cf*unitBallVolumeR3^2*(enlarge B C)^6

theorem one (m : MeasurableSet J) (d : J ⊆ Icc (-B.Tbar) B.T)
    (pp : 0 < p) (qp : 0 < q) (hx : Measurable X) (hv : Measurable V) :
    (∫⁻ z, test J skip C p q X V (position B z) (velocity B z) ∂phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (single B C*q^2) * volume J := by
  refine le_trans (lintegral_mono_ae ?_) (B.lemma_2_2_Wone m d (positive B C) pp qp
    hx (centre_meas skip q hv))
  filter_upwards [on_support B] with z hz
  exact dominate m pp qp (endpoint ..) (inner skip q hz d)

theorem square (m : MeasurableSet J) (d : J ⊆ Icc (-B.Tbar) B.T) (j : B.Short J)
    (bp : 0 < b) (lp : 0 < lam) (pp : 0 < p) (qp : 0 < q)
    (hx : Measurable X) (hv : Measurable V) (hz : Measurable Z) :
    (∫⁻ z, test J skip C p q X V (position B z) (velocity B z) *
      (BTest J b lam (position B z) Z)^2 ∂phaseDensity (B.f 0)) ≤
        ENNReal.ofReal (B.C_WB2 (enlarge B C)/b^2)*volume J := by
  refine le_trans (lintegral_mono_ae ?_) (B.lemma_2_2_WB2 m d j (positive B C) bp lp pp qp
    hx (centre_meas skip q hv) hz)
  filter_upwards [on_support B] with z h
  exact mul_le_mul_of_nonneg_right (dominate m pp qp (endpoint ..) (inner skip q h d)) zero_le

theorem mixed (m : MeasurableSet J) (d : J ⊆ Icc (-B.Tbar) B.T) (j : B.Short J)
    (bp : 0 < b) (lp : 0 < lam) (pp : 0 < p) (qp : 0 < q) (qu : q ≤ 1)
    (rn : 0 ≤ R) (hx : Measurable X) (hz : Measurable Z) (hu : Measurable U)
    (r : ∀ t ∈ J, ‖X t-Z t‖ ≤ R) :
    (∫⁻ z, BTest J b lam X (position B z) *
      test J skip C p q (position B z) (velocity B z) Z U ∂phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.C_mixed (enlarge B C) R)*BTest J b 1 X Z := by
  refine le_trans (lintegral_mono_ae ?_) (B.lemma_2_2_mixed m d j (positive B C) bp lp pp qp qu
    rn hx hz (centre_meas skip q hu) r)
  filter_upwards [on_support B] with z h
  exact mul_le_mul_of_nonneg_left (dominate m pp qp (inner skip q h d) (endpoint ..)) zero_le

end
end CoulombR12.ContactRules
