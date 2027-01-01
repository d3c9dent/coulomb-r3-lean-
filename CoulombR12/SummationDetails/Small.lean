import CoulombR12.SummationDetails.Tails

/-! For sizes below the cut, keep the coefficient free of constants and the half-slack exponent. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SummationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Counting
open TreeDetails
variable {N m n : ℕ} {U z D C M x b P κ τ : ℝ} {I : ℕ → ℝ} {S : Finset ℕ}
set_option synthInstance.maxSize 8192

lemma cutoff (hd : 0 ≤ D) (ht : 0 < τ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ κ*Real.log (1+D) < τ := by
  have a := Real.log_nonneg (show 1 ≤ 1+D by linarith)
  let k := τ/(τ+Real.log (1+D)+1)
  refine ⟨k,by unfold k; positivity,
    (div_lt_one (by positivity)).mpr (by linarith),?_⟩
  unfold k
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (by linarith) ht

lemma small (hx : 1 ≤ x) (hd : 0 ≤ D) (k : κ*Real.log (1+D) < τ)
    (r : (n:ℝ) < κ*Real.log x / 2) (b : ℝ) :
    D^n*x^b ≤ x^(b+τ/2) := by
  have xp := zero_lt_one.trans_le hx
  have a := Real.log_nonneg (show 1 ≤ 1+D by linarith)
  have e : (n:ℝ)*Real.log (1+D) ≤ Real.log x*(τ/2) := by
    linarith [mul_le_mul_of_nonneg_right r.le a,mul_le_mul_of_nonneg_left k.le (Real.log_nonneg hx)]
  rw [Real.rpow_add xp,mul_comm (x^b)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (pow_le_pow_left₀ hd (show D ≤ 1+D by linarith) n).trans ?_
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_rpow xp,mul_comm (τ/2)]
  exact e

lemma sizes (S : Finset ℕ) (hx : 1 ≤ x) (hk : κ < 1) :
    ((S.filter (fun n : ℕ => ¬κ*Real.log x/2 ≤ (n:ℝ))).card:ℝ) ≤ 1+Real.log x := by
  have l := Real.log_nonneg hx
  have s : S.filter (fun n : ℕ => ¬κ*Real.log x/2 ≤ (n:ℝ)) ⊆ Finset.range (⌊Real.log x⌋₊+1) := by
    intro i hi
    have t := lt_of_not_ge (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor (by linarith [mul_le_mul_of_nonneg_right hk.le l])))
  have d := Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_le_card s)
  rw [Finset.card_range,Nat.cast_add,Nat.cast_one] at d
  linarith [Nat.floor_le l]

end
end CoulombR12.SummationDetails
