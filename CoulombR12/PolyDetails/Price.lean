import CoulombR12.PolyDetails.Disjoint
import CoulombR12.PolyDetails.Count

/-! An explicit O(log N + 1/δ) bound for the total number of nodes, including the root. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.PolyDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}

def nodePrice (L : ℝ) (M : ℕ) :=
  1 + 2*(2 + 2 / Real.sqrt (1/(2*(1+L))) + (M:ℝ)*(1 / Real.log 2 + 2))

theorem node_price (X : TestGroup k) (low : X.N⁻¹ ≤ δ)
    (bound : ∀ m j, j < 2^m → value X m j ≤ C*X.N^2)
    (cp : 1 ≤ C) (M : ℕ)
    (bad : 0 < X.t₁ → ∀ m : ℕ, (X.t₁/(2:ℝ)^m)^2*(1+X.L₀) ≤ 1/2 →
      (Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval X m j)).card ≤ M) :
    ((nodes X δ C).card:ℝ) ≤ nodePrice X.L₀ M * (Real.log X.N + δ⁻¹) := by
  let Z := Real.log X.N + δ⁻¹
  let c := Real.sqrt (1/(2*(1+X.L₀)))
  let d := 1/Real.log 2 + 2
  have l := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ln := one_le_log_of_three_le X.hN3
  have dp := (inv_pos.mpr X.hN).trans_le low
  have lx : Real.log X.N ≤ Z := le_add_of_nonneg_right (by positivity)
  have z : 1 ≤ Z := ln.trans lx
  have D : δ⁻¹ ≤ Z := le_add_of_nonneg_left (zero_le_one.trans ln)
  have cp' : 0 ≤ c := Real.sqrt_nonneg _
  have w : ((branches X δ C).card:ℝ) ≤ 2*Z + 2/c*Z + (M:ℝ)*(d*Z) := by
    rcases (horizon X).eq_or_lt with e | h
    · rw [(singleton low bound e.symm).1,Finset.card_empty,Nat.cast_zero]
      have nz := zero_le_one.trans z
      unfold d
      positivity
    refine (split_count X h low cp M (bad h)).trans ?_
    have depth : (ceiling X:ℝ) + 1 ≤ d*Z := by
      have a := depth_log X
      have q : 0 ≤ 1/Real.log 2 + 1 := by positivity
      have b := mul_le_mul_of_nonneg_left lx q
      unfold d
      linarith
    refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_left depth (by positivity))
    · calc
        _ ≤ 2*1/δ := by gcongr; exact X.s_le_one
        _ = 2*δ⁻¹ := by rw [mul_one,div_eq_mul_inv]
        _ ≤ _ := by gcongr
    · calc
        _ = 2/c * X.t₁ := by unfold c; ring
        _ ≤ 2/c * Z := mul_le_mul_of_nonneg_left (X.s_le_one.trans z) (by positivity)
  have y : ((nodes X δ C).card:ℝ) ≤ 1+2*((branches X δ C).card:ℝ) := by
    exact_mod_cast node_bound X δ C
  change _ ≤ (1+2*(2+2/c+(M:ℝ)*d))*Z
  linarith

end
end CoulombR12.PolyDetails
