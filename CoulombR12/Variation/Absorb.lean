import CoulombR12.Variation.Bridge

/-! Choosing the variation parameter and absorbing the quadratic error. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Variation
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open Returns (growth growth_pos growth_one)
open Directional
variable {u f g h i j : ℝ → R3}
attribute [local irreducible] m

lemma correction_size (ha : 0 ≤ a) (hb : b ≤ S) (aT : a ≤ T) (bT : S-b ≤ T)
    (r : ℝ) (v w x : R3) :
    (‖front a r v‖ + ‖back b S r x w‖)^2 ≤
      3*T*r^2*(a*‖v‖^2+(S-b)*‖w‖^2) + 3*‖x‖^2 := by
  let A := front a r v
  let B := (b-S) • r • w
  have i : ‖A‖^2 ≤ T*r^2*(a*‖v‖^2) := by
    simp only [A,front,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    linarith only [mul_le_mul_of_nonneg_right aT
      (show 0 ≤ a*r^2*‖v‖^2 by positivity)]
  have k : ‖B‖^2 ≤ T*r^2*((S-b)*‖w‖^2) := by
    simp only [B,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    linarith only [mul_le_mul_of_nonneg_right bT
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg r)) (sq_nonneg ‖w‖))]
  apply (pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (add_le_add (le_refl ‖A‖) (norm_sub_le B x)) 2).trans
  linarith only [i,k,sq_nonneg (‖A‖-‖B‖),sq_nonneg (‖A‖-‖x‖),sq_nonneg (‖B‖-‖x‖)]

def penalty (P : Density T) (d : ℝ) := 1+P.M*T^2+3*cost P d*T

lemma penalty_pos (P : Density T) (d : ℝ) (h : 0 ≤ T) : 0 < penalty P d :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg P.m_nonneg (sq_nonneg _))) (mul_nonneg
      (mul_nonneg (by norm_num) (cost_nn P d h)) h)

lemma minimize {A B L : ℝ} (p : 0 < L)
    (h : ∀ r : ℝ, 2*r*A ≤ B + L*r^2*A) : A ≤ L*B := by
  have t := mul_le_mul_of_nonneg_left (h L⁻¹) p.le
  field_simp at t
  linarith

theorem Flight.absorb (F : Flight P f u j a b)
    (hb : b ≤ S) (sT : S ≤ T) (q : Nonnegative P S)
    (d0 : 0 < d) (h : d ≤ b-a) :
    a*‖u a‖^2+(S-b)*‖u b‖^2 ≤ penalty P d*(‖f b‖*‖u b‖+3*cost P d*‖f b‖^2) := by
  have n := F.ha.trans F.lt.le
  have t := n.trans F.hb
  apply minimize (penalty_pos _ _ t)
  intro r
  have b := correction_size F.ha hb (F.lt.le.trans F.hb) (by linarith) r (u a) (u b) (f b)
  unfold penalty
  linarith only [F.raw_bound hb sT q r d0 h,mul_le_mul_of_nonneg_left b (cost_nn P d t)]

end
end CoulombR12.Variation
