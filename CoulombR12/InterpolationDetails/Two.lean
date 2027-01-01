import CoulombR12.InterpolationDetails.Clip

/-! Both bounds for the physical integral J, extracted from the calculation in CycleMix.weak. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InterpolationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 CoulombR3.Section3 Repeat Sync
open Passages Angles Graph CycleMix
variable {N W H Q X M ζ ξ a u v : ℝ}

variable {f g : ℝ → ℝ} {E : Set ℝ}
open Passages.Mixed (kick Control)

theorem two_bounds (r : Regular u f) (t : Regular v g) (me : MeasurableSet E)
    (l : E ⊆ Icc 0 u) (m : E ⊆ Icc 0 v)
    (n : 1 ≤ N) (q : 0 < Q) (w : 0 ≤ W) (h : 1 ≤ H)
    (A₁ : Small N Q H f E) (B₁ : Diffuse N Q H W g v) :
    oriented N f g E ^ 2 ≤ H^4*(W/Q) ∧
    oriented N f g E ^ 2 ≤ H^2*Real.sqrt (Q*W) := by
  have np := zero_lt_one.trans_le n
  have hp := zero_lt_one.trans_le h
  have b := (Mixed.kick_le np t m).trans B₁.trace
  have p := Mixed.kick_nonneg np g E
  have d := Mixed.kick_nonneg np f E
  have one : oriented N f g E ^ 2 ≤ H^4 * (W/Q) := by
    have b := (first np r t me l m (fun x h => B₁.upper x (m h))).trans
      (mul_le_mul_of_nonneg_left A₁.trace (by positivity))
    exact (pow_le_pow_left₀ (nn np r t me l m) b 2).trans_eq (radial_sq np q w H)
  have two : oriented N f g E ^ 2 ≤ H^2 * Real.sqrt (Q*W) := by
    have c := second np r t me l m A₁.upper (Real.sqrt_nonneg _)
    have i := pow_le_pow_left₀ (nn np r t me l m) c 2
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at i
    refine i.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul A₁.trace b p (d.trans A₁.trace)) (by positivity)).trans_eq ?_)
    exact radial_schwarz np q w H
  exact ⟨one,two⟩

end
end CoulombR12.InterpolationDetails
