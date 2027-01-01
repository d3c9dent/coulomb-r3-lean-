import CoulombR12.StampDetails.Triple

/-! The ordered triple allocates enough to every pair and every subset of incidences. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.StampDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type*} [DecidableEq V] {s : Finset V} {a b c : V} {t : V → ℝ}

lemma difference (w : V) (h : ∀ i, 0 ≤ t i ∧ t i ≤ 1)
    (l : t a ≤ t b) (r : t b ≤ t c) :
    |t w - t b| ≤ share t a b c w := by
  have ha := h a
  have hb := h b
  have hc := h c
  have hw := h w
  rw [abs_le]
  unfold share
  split_ifs <;> subst_vars <;> constructor <;> linarith

lemma pair (i j : V) (h : ∀ i, 0 ≤ t i ∧ t i ≤ 1)
    (l : t a ≤ t b) (r : t b ≤ t c) :
    |t i-t j| ≤ share t a b c i + share t a b c j := by
  apply le_trans (abs_sub_le (t i) (t b) (t j))
  rw [abs_sub_comm (t b)]
  exact add_le_add (difference i h l r) (difference j h l r)

theorem subsets (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (h : ∀ i, 0 ≤ t i ∧ t i ≤ 1) (l : t a ≤ t b) (r : t b ≤ t c)
    (I : Finset V) (hI : I ⊆ s) :
    ((I.card:ℝ)-2) ≤ ∑ w ∈ I, share t a b c w ∧
    ∀ i j, i ∈ I → j ∈ I → i ≠ j → |t i-t j| ≤ ∑ w ∈ I, share t a b c w := by
  have z := fun w => unit (c:=c) w l (h a).1 (h b).2
  constructor
  · have v : (∑ w ∈ I, (1-share t a b c w)) ≤ ∑ w ∈ s, (1-share t a b c w) :=
      Finset.sum_le_sum_of_subset_of_nonneg hI fun i _ _ => sub_nonneg.mpr (z i).2
    simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
      total (t:=t) ab ac bc ha hb hc] at v
    linarith
  · intro i j hi hj hij
    have sub : ({i,j} : Finset V) ⊆ I := by
      intro w hw
      rw [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl <;> assumption
    refine (pair i j h l r).trans ?_
    rw [← Finset.sum_pair hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ => (z i).1

end
end CoulombR12.StampDetails
