import CoulombR12.SecantDetails.Width

/-! Last estimate in the secant proof on any measurable subset of a common stopped interval. Both inverse radii use suprema on that same set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.KernelTrace
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Repeat
open Passages Passages.Mixed SecantDetails
variable {s u N K : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}
set_option synthInstance.maxSize 8192

theorem trace (np : 0 < N) (F : Regular s r) (G : Regular u q)
    (l : J ⊆ Icc 0 s) (m : J ⊆ Icc 0 u) (me : MeasurableSet J)
    (kp : 0 ≤ K) :
    (∫ t in J, secantKernel K N (r t) (q t)) ≤
      K * (kick N r J * ceiling q J + kick N q J * ceiling r J) := by
  have v : IntegrableOn (fun t => secantKernel K N (r t) (q t)) J :=
    ((kernel np F G K).integrableOn_compact isCompact_Icc).mono_set
      fun _ ht => ⟨(l ht).1,le_min (l ht).2 (m ht).2⟩
  have a := (Mixed.integrable np F l 2).mul_const (ceiling q J)
  have b := (Mixed.integrable np G m 2).mul_const (ceiling r J)
  rw [kick,kick,← integral_mul_const,← integral_mul_const,← integral_add a b,← integral_const_mul]
  apply integral_mono_ae v ((a.add b).const_mul K)
  filter_upwards [ae_restrict_mem me] with t ht
  change secantKernel K N (r t) (q t) ≤ K * ((N*r t^2)⁻¹ * ceiling q J + (N*q t^2)⁻¹ * ceiling r J)
  rw [show secantKernel K N (r t) (q t) = K * ((N*r t^2)⁻¹ * (q t)⁻¹ +
    (N*q t^2)⁻¹ * (r t)⁻¹) by simp only [secantKernel,div_eq_mul_inv,mul_inv_rev]; ring]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (attained_bound G m ht) (by positivity))
      (mul_le_mul_of_nonneg_left (attained_bound F l ht) (by positivity))) kp

end
end CoulombR12.KernelTrace
