import CoulombR12.ScatteringLaw.Invariant

/-! Reduction of arbitrary nonnegative phase tests to the radial energy identity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ScatteringLaw
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open Scattering
variable {N t u Q H c C p A B R T : ℝ} {x y v w : R3} {z : PhasePoint} {k : Bool}

variable {f : R3 → ℝ≥0∞} {a : ℝ → ℝ≥0∞} {b : ℝ≥0∞}

lemma norm_jump (hn : 0 < N) (hy : y ≠ 0) (x : R3) (k : Bool) :
    ‖jump N k (y,x)‖ = Real.sqrt (‖x‖^2 + 4/(N*‖y‖)) := by
  simp only [jump,hy,↓reduceIte]
  cases k
  · exact (speeds hn (z:=(y,x)) hy).2
  exact (speeds hn (z:=(y,x)) hy).1

lemma prof_int (m : Measurable f) :
    (∫⁻ x : R3, profile f ‖x‖) = ∫⁻ x, f x := by
  simp_rw [prof_eq m]
  exact avg_int m

theorem disintegrate (R : ℝ) (hn : 0 < N) (k : Bool) (p : Measurable a) (m : Measurable f)
    (bound : ∀ A : ℝ, 0 ≤ A →
      (∫⁻ x : R3, a ‖x‖ * profile f (Real.sqrt (‖x‖^2+A))) ≤ b) :
    (∫⁻ z, kernel R a z * f (jump N k z)) ≤ volume (closedBall (0:R3) R)*b := by
  have l : Measurable (fun z => kernel R a z * profile f ‖jump N k z‖) :=
    (kernel_meas p R).mul ((prof_meas m).comp (jump_meas hn k).norm)
  rw [radialize R hn k p m,Measure.volume_eq_prod R3 R3,
    lintegral_prod _ l.aemeasurable,mul_comm,← lintegral_indicator_const measurableSet_closedBall]
  apply lintegral_mono
  intro y
  by_cases h : y ≠ 0 ∧ ‖y‖ ≤ R
  · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr h.2)]
    simp only [kernel,ite_eq_left h,norm_jump hn h.1]
    exact bound (4/(N*‖y‖)) (by positivity)
  simp only [kernel,h,↓reduceIte,zero_mul,lintegral_zero]
  exact bot_le

end
end CoulombR12.ScatteringLaw
