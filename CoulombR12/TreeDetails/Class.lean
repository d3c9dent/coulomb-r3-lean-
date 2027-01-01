import CoulombR12.TreeDetails.Profiles
import CoulombR12.TreeDetails.Family

/-! The multinomial factor and its support on the three actual layer sizes. -/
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

def term (C z : ℝ) (h j l : ℕ) :=
  (4*C*z)^h/h.factorial * ((z*h)^j*(z*j)^l/(j.factorial*(l.factorial:ℝ)))

lemma term_nn (c : 0 ≤ U) (t : 0 ≤ z) (h j l : ℕ) :
    0 ≤ term (constant U) z h j l := by
  have := constant_pos c
  unfold term
  positivity

def batch (V : Type) [Fintype V] (m : ℕ) (U : ℝ) (w : Fin 3 → ℕ) :=
  ∑ c : Class V w, contribution m U c.val

theorem batch_le (hm : 0 < m) (hn : Fintype.card V ≤ 101*m) (u : 0 ≤ U)
    (w : Fin 3 → ℕ) :
    batch V m U w ≤ (Fintype.card V).factorial /
      ((w 0).factorial*((w 1).factorial:ℝ)*(w 2).factorial) * layer (constant U) w := by
  have x : (Fintype.card (Class V w):ℝ) ≤ (Fintype.card V).factorial /
      ((w 0).factorial*((w 1).factorial:ℝ)*(w 2).factorial) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast multiplicity V w
  refine le_trans ?_ (mul_le_mul_of_nonneg_right x (layer_nn u w))
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  exact Finset.sum_le_sum fun c _ => (family hm hn u c.val).trans
    (by rw [c.property])

theorem batch_nonzero {w : Fin 3 → ℕ} (ne : batch V m U w ≠ 0) :
    1 ≤ w 0 ∧ w 0 + w 1 + w 2 = Fintype.card V := by
  obtain ⟨c,_,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  obtain ⟨t,_,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [← c.property]
  refine ⟨?_,pop_sum _⟩
  rw [←t.property,pop_center]
  exact height_pos _

end
end CoulombR12.TreeDetails
