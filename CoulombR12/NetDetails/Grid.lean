import CoulombR12.NetDetails.Rows

/-! All index choices before the sample. Prefix zero and equal left and right endpoints are included. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.NetDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open ProbeDetails
open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D γ δ : ℝ} {i : Fin k} {X V : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]

abbrev Grid (n : ℕ) := Fin (n^20+1)
abbrev Prefix (B : VlasovBackground) (n : ℕ) :=
  {j : Grid n // timeGridPoint n j.val ≤ B.T}
abbrev Point (B : VlasovBackground) (n m : ℕ) := Fin m × Prefix B n
def endPoint (p : Point B n m) := timeGridPoint n p.2.val.val

theorem times (p : Point B n m) : endPoint p ∈ Icc 0 B.T :=
  ⟨by unfold endPoint timeGridPoint timeGridStep; positivity,p.2.property⟩

theorem to_grid (np : 1 ≤ n) {j : ℕ} (tj : timeGridPoint n j ≤ B.T) :
    j < n^20+1 := by
  have a : (0:ℝ) < n := by exact_mod_cast np
  have u := tj.trans B.hT_le_one
  unfold timeGridPoint timeGridStep at u
  rw [←div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at u
  exact Nat.lt_succ_of_le (by exact_mod_cast u)

variable {R₀ : Fin m → ℝ}
abbrev Tables (B : VlasovBackground) (K n : ℕ) (R₀ : Fin m → ℝ) (C D : ℝ) :=
  ∀ p : Point B n m, Table B K n (R₀ p.1) (endPoint p) C D

abbrev Entry (T : Tables B K n R₀ C D) :=
  Σ p : Point B n m, Fin (T p).size × Grid n × Grid n

theorem entries (T : Tables B K n R₀ C D) (np : 1 ≤ n) (mn : m ≤ n) :
    (Fintype.card (Entry T) : ℝ) ≤
      8 * (n:ℝ)^61 * Real.exp (D*(probeLog n)^2) := by
  let L := Real.exp (D*(probeLog n)^2)
  have a : (1:ℝ) ≤ n := by exact_mod_cast np
  have e : (Fintype.card (Grid n):ℝ) ≤ 2*(n:ℝ)^20 := by
    rw [Fintype.card_fin]
    push_cast
    linarith [one_le_pow₀ (n:=20) a]
  have h : (Fintype.card (Point B n m):ℝ) ≤ (n:ℝ)*(2*(n:ℝ)^20) := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast mn) (le_trans
      (by exact_mod_cast (Fintype.card_subtype_le (fun j : Grid n => timeGridPoint n j.val ≤ B.T))) e)
      (by positivity) (by positivity)
  unfold Entry
  rw [Fintype.card_sigma,Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Point B n m, L*((2*(n:ℝ)^20)*(2*(n:ℝ)^20)) := by
      refine Finset.sum_le_sum (fun p _ => ?_)
      rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
      push_cast
      exact mul_le_mul (T p).bound (mul_self_le_mul_self (by positivity) e) (by positivity) (by positivity)
    _ = (Fintype.card (Point B n m):ℝ) * (L*((2*(n:ℝ)^20)*(2*(n:ℝ)^20))) := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (by dsimp [L]; positivity)).trans_eq (by dsimp [L]; ring)

end
end CoulombR12.NetDetails
