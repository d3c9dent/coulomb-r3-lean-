import CoulombR12.MomentDetails.First

/-! The second line of (firstmoment) and the simultaneous assertion, with the shortness assumption confined to the second line. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.MomentDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {x v g F : ℝ → R3} {w : ℝ → ℝ} {a b t s c d u C E B H : ℝ}

def constant (C : ℝ) := (2+C) * Real.exp (2*C)

theorem second (h : Data x v g F w a b s) (short : b-a ≤ 1)
    (cp : 0 ≤ C) (mc : moment w a b c ≤ C) :
    total v F a b ≤ 3*constant C*(1+∫ t in a..b,w t)*(initial v g a b s+‖x s‖) := by
  have ep := initial_nn h
  have bp := weight_nn h
  obtain ⟨u,v₁⟩ := h.anchor
  rw [mul_assoc 3,mul_assoc 3]
  apply join h
  · have sub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right v₁
    have f := restrict h (right_mem_Icc.mpr u) sub
    obtain ⟨l,m⟩ := smaller h le_rfl u v₁ c
    have r := (first_moment_estimate_backward_ac u (by linarith) cp ep f.ac f.deriv f.meas
      f.integ f.nonneg f.law f.size (fun _ ht => step h (sub ht))).2 c (m.trans mc)
    exact Control.mono r (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl l) (by positivity)) (by positivity))
  have sub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left u
  have f := restrict h (left_mem_Icc.mpr v₁) sub
  obtain ⟨l,m⟩ := smaller h u v₁ le_rfl c
  have r := (first_moment_estimate_forward_ac v₁ (by linarith) cp ep f.ac f.deriv f.meas
    f.integ f.nonneg f.law f.size (fun _ ht => step h (sub ht))).2 c (m.trans mc)
  exact Control.mono r (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl l) (by positivity)) (by positivity))

theorem firstmoment (C : ℝ) (cp : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b s : ℝ, ∀ x v g F : ℝ → R3, ∀ w : ℝ → ℝ,
      Data x v g F w a b s →
      let B := ∫ t in a..b, w t
      let E := initial v g a b s
      (moment w a b s ≤ C → total v F a b ≤ K*(E+B*‖x s‖)) ∧
      (b-a ≤ 1 → (∃ c, moment w a b c ≤ C) → total v F a b ≤ K*(1+B)*(E+‖x s‖)) := by
  refine ⟨max (3*coefficient C) (3*constant C),by unfold coefficient constant; positivity,?_⟩
  intro a b s x v g F w h B E
  have ep : 0 ≤ E := initial_nn h
  have bp : 0 ≤ B := weight_nn h
  refine ⟨fun m => (first h cp m).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
    (add_nonneg ep (mul_nonneg bp (norm_nonneg _)))),?_⟩
  rintro short ⟨c,m⟩
  exact (second h short cp m).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (add_nonneg zero_le_one bp))
    (add_nonneg ep (norm_nonneg _)))

end
end CoulombR12.MomentDetails
