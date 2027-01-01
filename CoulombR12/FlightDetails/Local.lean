import CoulombR12.FlightDetails.Cubic

/-! The cubic error for absolutely continuous velocities with a matrix in the closed convex hull, in either time order. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FlightDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

theorem local_deviation (P : Density T) {y w : ℝ → R3} {A : ℝ → R3 →L[ℝ] R3}
    (short : P.M * |b-a|^2 ≤ 1/4)
    (hc : ContinuousOn y (uIcc a b))
    (hy : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt y (w t) t)
    (hac : AbsolutelyContinuousOnInterval w a b) (zero : y a = 0) (initial : w a = v)
    (ha : ∀ᵐ t ∂volume.restrict (uIcc a b),
      A t ∈ closure (convexHull ℝ (range ((Window.canonical P).spatial t))) ∧
      HasDerivAt w (A t (y t)) t) :
    ‖y b - (b-a) • v‖ ≤ P.M * |b-a|^3 * ‖v‖ := by
  refine cubic (g:=fun t => A t (y t)) P.m_nonneg short hc hac.continuousOn ?_ ?_ ?_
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
end CoulombR12.FlightDetails
