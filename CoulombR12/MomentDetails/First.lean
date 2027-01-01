import CoulombR12.MomentDetails.Join

/-! A bound in terms of the first moment at the anchor with the constant 3(1+C exp C+exp C). -/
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

def coefficient (C : ℝ) := 1+C*Real.exp C+Real.exp C

lemma absorb {r : ℝ} (cp : 0 ≤ C) (ep : 0 ≤ E) (bp : 0 ≤ B) (xp : 0 ≤ u) (m : r ≤ B) :
    (1+C*Real.exp C)*E+Real.exp C*r*u ≤ coefficient C*(E+B*u) ∧
      C*Real.exp C*E+Real.exp C*r*u ≤ coefficient C*(E+B*u) := by
  have a : Real.exp C*r*u ≤ Real.exp C*B*u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m (Real.exp_pos _).le) xp
  have b : 0 ≤ Real.exp C*E := by positivity
  have c : 0 ≤ (1+C*Real.exp C)*B*u := by positivity
  unfold coefficient
  constructor <;> linarith only [a,b,c,ep]

/-- No restriction on the length. In particular the anchor need not
be an endpoint and the force integral is over both sides. -/
theorem first (h : Data x v g F w a b s) (cp : 0 ≤ C) (mc : moment w a b s ≤ C) :
    total v F a b ≤ 3*coefficient C*(initial v g a b s+(∫ t in a..b,w t)*‖x s‖) := by
  have ep := initial_nn h
  have bp := weight_nn h
  obtain ⟨u,v₁⟩ := h.anchor
  rw [mul_assoc]
  apply join h
  · have sub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right v₁
    have f := restrict h (right_mem_Icc.mpr u) sub
    obtain ⟨l,m⟩ := smaller h le_rfl u v₁ s
    have r := FirstMoment.backward_ac u cp ep f.ac f.deriv f.meas f.integ f.nonneg
      f.law f.size (fun _ ht => step h (sub ht)) (m.trans mc)
    obtain ⟨z,y⟩ := absorb cp ep bp (norm_nonneg (x s)) l
    exact ⟨fun t ht => (r.1 t ht).trans z,r.2.trans y⟩
  have sub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left u
  have f := restrict h (left_mem_Icc.mpr v₁) sub
  obtain ⟨l,m⟩ := smaller h u v₁ le_rfl s
  have r := FirstMoment.forward_ac v₁ cp ep f.ac f.deriv f.meas f.integ f.nonneg
    f.law f.size (fun _ ht => step h (sub ht)) (m.trans mc)
  obtain ⟨z,y⟩ := absorb cp ep bp (norm_nonneg (x s)) l
  exact ⟨fun t ht => (r.1 t ht).trans z,r.2.trans y⟩

end
end CoulombR12.MomentDetails
