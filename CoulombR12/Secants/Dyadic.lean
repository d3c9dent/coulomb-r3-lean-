import CoulombR12.Secants.Box

/-! Logarithmic summation of borderline dyadic estimates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Secants
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Exceptional (dFlow blockA blockB dFlow_deriv dFlow_cont blockB_cont)
open Returns (growth)
open scoped RealInnerProductSpace Interval
variable {T a b s t r c d ε δ : ℝ} {x v w ξ η : R3} {z y : PhasePoint} {P : Density T}
attribute [local irreducible] Density.move
open Shooting
open Exceptional (global_taylor Taylor Taylor_nn dPos dPos_deriv)
open Returns
variable {α p q R : ℝ} {h : PhasePoint}

/-- The borderline logarithm, retained before any loss in the power. -/
def cost (p : ℝ) := p^3*(1+|Real.log p|)

theorem cost_nn (hp : 0 ≤ p) : 0 ≤ cost p := by unfold cost; positivity

lemma cutoff (hp : 0 < p) (he : ε ≤ 1) :
    ∃ n : ℕ, ε / 2^n ≤ p ∧ (n:ℝ) ≤ 2*|Real.log p|+1 := by
  let n := ⌈2*|Real.log p|⌉₊
  have b : 2*|Real.log p| ≤ (n:ℝ) := Nat.le_ceil _
  refine ⟨n,?_,(Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*|Real.log p|)).le⟩
  apply (div_le_div_of_nonneg_right he (by positivity : (0:ℝ) ≤ 2^n)).trans
  rw [← Real.log_le_log_iff (by positivity) hp,one_div,Real.log_inv,Real.log_pow]
  nlinarith [Real.log_two_gt_d9,neg_le_abs (Real.log p),Nat.cast_nonneg (α:=ℝ) n]

lemma steps {Z : ℝ → ℝ} {L : ℝ} (he : 0 < ε)
    (h : ∀ α : ℝ, 0 < α → α ≤ ε → Z α ≤ Z (α/2) + L) (n : ℕ) :
    Z ε ≤ Z (ε/2^n) + n*L := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u := h (ε/2^n) (by positivity)
      (div_le_self he.le (one_le_pow₀ (by norm_num)))
    rw [show ε/2^n/2 = ε/(2^n*2) by ring] at u
    rw [pow_succ,Nat.cast_succ]
    linarith

theorem dyadic {Z : ℝ → ℝ} {B C : ℝ} (hp : 0 < p)
    (he : 0 < ε) (hu : ε ≤ 1) (b : 0 ≤ B) (c : 0 ≤ C)
    (inner : ∀ r : ℝ, 0 < r → r ≤ p → Z r ≤ B*p^3)
    (h : ∀ α : ℝ, 0 < α → α ≤ ε → Z α ≤ Z (α/2) + C*p^3) :
    Z ε ≤ (B + 2*C) * cost p := by
  obtain ⟨n,t,l⟩ := cutoff hp hu
  apply (steps he h n).trans
  apply (add_le_add (inner _ (by positivity) t)
    (mul_le_mul_of_nonneg_right l (show 0 ≤ C*p^3 by positivity))).trans
  unfold cost
  linarith only [show 0 ≤ B*p^3*|Real.log p| by positivity,show 0 ≤ C*p^3 by positivity]

end
end CoulombR12.Secants
