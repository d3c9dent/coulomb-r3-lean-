import CoulombR12.FlightDetails.Cubic

/-! Deviation from free flight for the original almost-everywhere matrix hypothesis, in either direction through zero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.SeparationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background
open scoped Interval
variable {T a b u s t C : ℝ} {P : Density T} {v : R3} {μ : Measure PhasePoint}
  {force : ℝ → R3}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

theorem error (P : Density T) {y w : ℝ → R3} {A : ℝ → R3 →L[ℝ] R3}
    (short : |b-a| ≤ Local.localTime P.M)
    (hc : ContinuousOn y (uIcc a b))
    (hy : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt y (w t) t)
    (hac : AbsolutelyContinuousOnInterval w a b) (zero : y a = 0) (initial : w a = v)
    (ha : ∀ᵐ t ∂volume.restrict (uIcc a b),
      A t ∈ closure (convexHull ℝ (range ((Window.canonical P).spatial t))) ∧
      HasDerivAt w (A t (y t)) t) :
    ‖y b - (b-a) • v‖ ≤ P.M * |b-a|^3 * ‖v‖ := by
  have small := Local.localTime_le P.m_nonneg short
  refine FlightDetails.cubic (g:=fun t => A t (y t)) P.m_nonneg (by linarith only [small])
    hc hac.continuousOn ?_ ?_ ?_
  · intro t ht
    have sub := uIcc_subset_uIcc left_mem_uIcc ht
    have bounds := (Icc_subset_Icc_iff (show min a t ≤ max a t from min_le_max)).mp
      (show Icc (min a t) (max a t) ⊆ Icc (min a b) (max a b) from sub)
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right (hc.mono sub)
      (fun r hr => (hy r (Ioo_subset_Ioo bounds.1 bounds.2 hr)).hasDerivWithinAt)
      (hac.continuousOn.mono sub).intervalIntegrable,zero,sub_zero]
  · intro t ht
    rw [← initial]
    exact (Detail.velocity_increment hac (ha.mono fun _ h => h.2) left_mem_uIcc ht).2
  · filter_upwards [ha] with t h
    have inc : range ((Window.canonical P).spatial t) ⊆ closedBall 0 P.M := by
      rintro _ ⟨x,rfl⟩
      rw [mem_closedBall,dist_zero_right]
      exact (Window.canonical P).spatial_bound t x
    have H := closure_minimal (convexHull_min inc (convex_closedBall ..)) isClosed_closedBall h.1
    rw [mem_closedBall,dist_zero_right] at H
    exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right H (norm_nonneg _))


end
end CoulombR12.SeparationDetails
