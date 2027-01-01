import CoulombR12.Returns.TwoTime
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Absolutely continuous velocities for the short-time two-position lemma. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Detail
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w ξ η : R3} {z : PhasePoint}
  {P : Density T}
set_option maxHeartbeats 900000

/-- Fundamental theorem for the vector-valued absolutely continuous
velocity, with either choice of time order. -/
lemma velocity_increment {x u : ℝ → R3} (hac : AbsolutelyContinuousOnInterval x a b)
    (hv : ∀ᵐ r ∂volume.restrict (uIcc a b), HasDerivAt x (u r) r)
    (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) :
    IntervalIntegrable u volume s t ∧ x t - x s = ∫ r in s..t, u r := by
  let L : R3 ≃L[ℝ] (Fin 3 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let p : Fin 3 → R3 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have sub := uIcc_subset_uIcc hs ht
  have coord (i : Fin 3) := ((p i).lipschitzWith.comp_absolutelyContinuousOnInterval hac).mono sub
  have eq (i : Fin 3) : deriv (p i ∘ x) =ᵐ[volume.restrict (Ι s t)] (fun r => p i (u r)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (uIoc_subset_uIcc.trans sub) hv] with r hr
    exact ((p i).hasFDerivAt.comp_hasDerivAt r hr).deriv
  have hi : IntervalIntegrable u volume s t := by
    rw [intervalIntegrable_iff,IntegrableOn,← L.integrable_comp_iff,integrable_pi_iff]
    intro i
    exact intervalIntegrable_iff.mp ((coord i).intervalIntegrable_deriv.congr_ae (eq i))
  refine ⟨hi,L.injective ?_⟩
  funext i
  change p i (x t - x s) = p i (∫ r in s..t, u r)
  rw [map_sub,← (p i).intervalIntegral_comp_comm hi,
    ← intervalIntegral.integral_congr_ae_restrict (eq i)]
  exact (coord i).integral_deriv_eq_sub.symm

/-- R12, Lemma on local separation. The matrix need only belong to the
closed convex hull almost everywhere. The derivative of the extended
field is zero on negative times. No global smallness assumption occurs. -/
theorem lemma_separation (P : Density T) {y w : ℝ → R3} {A : ℝ → R3 →L[ℝ] R3}
    (short : |b-a| ≤ Local.localTime P.M)
    (hc : ContinuousOn y (uIcc a b))
    (hy : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt y (w t) t)
    (hac : AbsolutelyContinuousOnInterval w a b) (zero : y a = 0) (initial : w a = v)
    (ha : ∀ᵐ t ∂volume.restrict (uIcc a b),
      A t ∈ closure (convexHull ℝ (range ((Window.canonical P).spatial t))) ∧
      HasDerivAt w (A t (y t)) t) :
    (14/15:ℝ) * |b-a| * ‖v‖ ≤ ‖y b‖ := by
  have small := Local.localTime_le P.m_nonneg short
  rw [show (14/15:ℝ) = 1-1/15 by norm_num]
  refine Local.separation (g:=fun t => A t (y t)) (r:=1/15) P.m_nonneg
    (by norm_num) (by linarith only [small]) hc hac.continuousOn ?_ ?_ ?_
  · intro t ht
    have sub := uIcc_subset_uIcc left_mem_uIcc ht
    have bounds := (Icc_subset_Icc_iff (show min a t ≤ max a t from min_le_max)).mp
      (show Icc (min a t) (max a t) ⊆ Icc (min a b) (max a b) from sub)
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right (hc.mono sub)
      (fun r hr => (hy r (Ioo_subset_Ioo bounds.1 bounds.2 hr)).hasDerivWithinAt)
      (hac.continuousOn.mono sub).intervalIntegrable,zero,sub_zero]
  · intro t ht
    rw [← initial]
    exact (velocity_increment hac (ha.mono fun _ h => h.2) left_mem_uIcc ht).2
  · filter_upwards [ha] with t h
    have inc : range ((Window.canonical P).spatial t) ⊆ closedBall 0 P.M := by
      rintro _ ⟨x,rfl⟩
      rw [mem_closedBall,dist_zero_right]
      exact (Window.canonical P).spatial_bound t x
    have H := closure_minimal (convexHull_min inc (convex_closedBall ..)) isClosed_closedBall h.1
    rw [mem_closedBall,dist_zero_right] at H
    exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right H (norm_nonneg _))

end
end CoulombR12.Detail
