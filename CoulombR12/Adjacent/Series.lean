import CoulombR12.Adjacent.Drop

/-! The dyadic cost is summable, including infinitely many arbitrarily small gaps. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.Adjacent
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {a d D u r s h j P : ℝ}

def bin (D : ℝ) (n : ℕ) := D / 2^n

lemma bin_pos (v : 0 < D) (n : ℕ) : 0 < bin D n := by unfold bin; positivity

lemma bin_next (D : ℝ) (n : ℕ) : bin D (n+1) = bin D n/2 := by
  rw [bin,bin,pow_succ]
  ring

lemma total (p : 0 < a) (q : 0 < D) (n : ℕ) :
    ∑ i ∈ Finset.range n, price a (bin D i) ≤ 8*min D a := by
  have k (m : ℕ) : ∑ i ∈ Finset.range m, price a (bin D i) +
      potential a (bin D m) ≤ potential a D := by
    induction m with
    | zero => simp [bin]
    | succ m ih =>
      rw [Finset.sum_range_succ,bin_next,add_assoc]
      exact (add_le_add le_rfl (drop p (bin_pos q m))).trans ih
  exact (le_add_of_nonneg_right (bounds p (bin_pos q n)).1).trans
    ((k n).trans (bounds p q).2)

theorem series (p : 0 < a) (q : 0 < D) :
    Summable (fun i => price a (bin D i)) ∧
      (∑' i : ℕ, price a (bin D i)) ≤ 8*min D a :=
  ⟨summable_of_sum_range_le (fun n => pos p (bin_pos q n)) (total p q),
    Real.tsum_le_of_sum_range_le (fun n => pos p (bin_pos q n)) (total p q)⟩

end
end CoulombR12.Adjacent
