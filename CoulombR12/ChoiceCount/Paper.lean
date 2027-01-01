import CoulombR12.ChoiceCount.Masks

/-! R12 discrete choices with the number of dyadic levels and the full label count. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChoiceCount
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3 Coordinates Coordinates.Range Coordinates.Replay
open FirstEquality Counting
variable {N n k m g J : ℕ} {H : Full N} {r : Coordinates.Range}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.J

open Selection (levels)

def total (r : Coordinates.Range) (N n k : ℕ) :=
  ∑ S ∈ groups N n, ∑ H ∈ hosts r N k (S : Set (Fin N)), ∑ a : Record r H, multiplicity a

lemma total_le (r : Coordinates.Range) {L : ℕ} (l : levels N = L+1) (n k : ℕ) :
    total r N n k ≤ amount r N n k L * 4^k := by
  unfold total amount
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro S _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro H h
  have e := (Finset.mem_filter.mp h).2.2.1
  refine (Finset.sum_le_sum (fun a _ => multiplicity_le a l e)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_prod (Record r H) (Extra r.g k L),mul_assoc]

lemma impossible (r : Coordinates.Range) (N n k : ℕ) (h : k+1 < n) :
    total r N n k = 0 := by
  apply Finset.sum_eq_zero
  intro S a
  apply Finset.sum_eq_zero
  intro H e
  have z := hosts_size e
  rw [Set.fintypeCard_eq_ncard,Set.ncard_coe_finset,(Finset.mem_powersetCard.mp a).2] at z
  exact (h.not_ge z).elim

def constant (r : Coordinates.Range) :=
  Real.exp 1 * base r * (1/Real.log 2+2)^(2*r.g)

/-- (eq:countchoices) for the union of all ordinary and specified records
with their actual masks. The number of stages occurs only in the polynomial
degree and coefficient. This covers the single-vertex case as well. -/
theorem paper (r : Coordinates.Range) (N n k : ℕ) (l : 1 ≤ Real.log N) :
    (total r N n k : ℝ) ≤ constant r * (1+(k:ℝ))^degree r *
      (1+Real.log N)^(2*r.g) * (1024*Real.exp 1)^k * (N:ℝ)^n := by
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have z : 0 < Real.log N := zero_lt_one.trans_le l
  by_cases h : n ≤ k+1
  case neg =>
    rw [impossible r N n k (lt_of_not_ge h),Nat.cast_zero]
    unfold constant
    positivity
  let L := ⌈Real.logb 2 (N:ℝ)⌉₊
  have e : levels N = L+1 := rfl
  have a := (Nat.cast_le (α:=ℝ)).mpr (total_le r e n k)
  push_cast at a
  have b := countchoices r N n k L h
  have q : 1+(L:ℝ) ≤ (1/Real.log 2+2)*(1+Real.log N) := by
    have f := Budget.dyadic (n:=N) l
    rw [e,Nat.cast_add,Nat.cast_one,add_comm] at f
    exact f.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  refine a.trans ((mul_le_mul_of_nonneg_right b (by positivity)).trans ?_)
  refine le_trans (b := Real.exp 1 * base r * (1+(k:ℝ))^degree r *
    ((1/Real.log 2+2)*(1+Real.log N))^(2*r.g) * (256*Real.exp 1)^k * (N:ℝ)^n * 4^k) ?_ ?_
  · gcongr
  apply le_of_eq
  unfold constant
  rw [mul_pow,mul_pow,mul_pow,show (1024:ℝ)^k = 256^k * 4^k by rw [← mul_pow];norm_num]
  ring

end
end CoulombR12.ChoiceCount
