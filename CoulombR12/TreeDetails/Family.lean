import CoulombR12.TreeDetails.Height

/-! The parent map costs at most 4^h h! on the labelled core. The two other layers cost h^j j^l. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TreeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Counting
open SimpleGraph
variable {V : Type} [Fintype V] {D : SimpleGraph V} {m k r h : ℕ} {U z : ℝ}
set_option synthInstance.maxSize 8192

lemma labeled_core (h : ℕ) : (h:ℝ)^h ≤ 4^h * h.factorial := by
  refine (exp_term (Nat.cast_nonneg h) h).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have e : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_three]
  exact (show Real.exp h = Real.exp 1 ^ h by rw [← Real.exp_natCast_mul,mul_one]).le.trans
    (pow_le_pow_left₀ (Real.exp_pos _).le e h)

def contribution (m : ℕ) (U : ℝ) (c : Colors V) :=
  ∑ t : Family c, prob t.1.val m U

def layer (C : ℝ) (w : Fin 3 → ℕ) :=
  (4*C)^(w 0)*(w 0:ℝ)^(w 1)*(w 1:ℝ)^(w 2)

lemma constant_pos (u : 0 ≤ U) : 0 < constant U := by unfold constant; positivity

lemma layer_nn (u : 0 ≤ U) (w : Fin 3 → ℕ) : 0 ≤ layer (constant U) w := by
  have := constant_pos u
  unfold layer
  positivity

lemma family (hm : 0 < m) (hn : Fintype.card V ≤ 101*m) (u : 0 ≤ U)
    (c : Colors V) :
    contribution m U c ≤ layer (constant U) (pop c) := by
  have p := constant_pos u
  let h := pop c 0
  let j := pop c 1
  let l := pop c 2
  have b : (Fintype.card (Family c):ℝ) ≤ 4^h * h.factorial * (h:ℝ)^j * (j:ℝ)^l := by
    refine le_trans (b:=(h:ℝ)^h * (h:ℝ)^j * (j:ℝ)^l) ?_ ?_
    · exact_mod_cast family_bound c
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (labeled_core h) (by positivity)) (by positivity)
  calc
    _ ≤ ∑ _t : Family c, constant U ^ h / h.factorial := by
      apply Finset.sum_le_sum
      intro t _
      have q : h = height t.1.val := (congrArg (fun d => pop d 0) t.2.symm).trans
        (pop_center t.1)
      rw [q]
      exact priced t.1.2 hm ((height_card t.1.2).trans hn) u
    _ = (Fintype.card (Family c):ℝ) * (constant U ^ h / h.factorial) := by simp
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right b (by positivity :
        (0:ℝ) ≤ constant U ^ h / h.factorial)).trans (le_of_eq ?_)
      change _ = (4*constant U)^h*(h:ℝ)^j*(j:ℝ)^l
      rw [mul_pow]
      field_simp

end
end CoulombR12.TreeDetails
