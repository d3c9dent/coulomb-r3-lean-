import CoulombR12.SelectionDetails.Reindex

/-! Rank shifts at a saturated rank. Terms beyond the specified interval contribute zero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SelectionDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m K R n q : ℕ}
  {N δ α ε c B L : ℝ}
local notation "Graph" => ConnStampedSubgraph G (Fin m)

variable {W : ConnStampedSubgraph G (Fin m) → ℝ}
  (F : Finset (Sym2 V)) (hw : ∀ X, 0 ≤ W X)
  (hn : 1 < N) (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
  (gap : ∀ j < R, α < rankThreshold K δ j - rankThreshold K δ (j+1))
  (hz : ∀ j ≤ R, rankSum F W j ≤ N ^ rankThreshold K δ j)
  (hq : q ≤ R) (eq : rankSum F W q = N ^ rankThreshold K δ q)
include hw hn hk hd hu gap hz hq eq

theorem up_plain (j : ℕ) :
    up F ⊥ W R (plain29 q) j ≤ N^(-α*(j:ℝ))*selectionZ F ⊥ R (plain29 q) W := by
  have np : 0 < N := by linarith
  rw [plain_z29 F W R q hq,eq,up,Finset.sum_eq_single_of_mem q
    (Finset.mem_range.mpr (by omega))]
  · by_cases h : q+j ≤ R
    · rw [ite_eq_left h,plain29,ite_eq_left rfl,one_mul,←Real.rpow_add np]
      exact ((spec_le29 F ⊥ W hw _).trans (hz _ h)).trans
        (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith [(gap29 hk hd hu gap q j h).1]))
    · rw [ite_eq_right h]
      positivity
  · intro g _ ne
    simp [plain29,ne]

theorem down_plain (i : ℕ) (hi : i ≤ 2) :
    down F ⊥ W R (plain29 q) (fun _ => N^(-4/(K:ℝ))) i ≤
      N^(-min (1/(K:ℝ)) (2*α))*selectionZ F ⊥ R (plain29 q) W := by
  have np : 0 < N := by linarith
  rw [plain_z29 F W R q hq,eq,down,Finset.sum_eq_single_of_mem q
    (Finset.mem_range.mpr (by omega))]
  · rw [plain29,ite_eq_left rfl,one_mul,specifiedRankSumInt]
    split
    next z =>
      have h : i ≤ q := by omega
      rw [show ((q:ℤ)-i).toNat = q-i by omega]
      have a := (spec_le29 F ⊥ W hw (q-i)).trans (hz _ (by omega))
      refine (mul_le_mul_of_nonneg_left a (Real.rpow_pos_of_pos np _).le).trans ?_
      rw [←Real.rpow_add np,←Real.rpow_add np]
      apply Real.rpow_le_rpow_of_exponent_le hn.le
      have b := (gap29 hk hd hu gap (q-i) i (by omega)).2
      rw [Nat.sub_add_cancel h] at b
      have c := mul_le_mul_of_nonneg_left (show (i:ℝ) ≤ 2 by exact_mod_cast hi)
        (show 0 ≤ 3/2/(K:ℝ) by positivity)
      rw [show 3/2/(K:ℝ) = 3/2*(1/K) by ring] at b c
      rw [show -4/(K:ℝ) = -4*(1/K) by ring]
      linarith only [b,c,min_le_left (1/(K:ℝ)) (2*α)]
    next =>
      rw [mul_zero]
      positivity
  · intro g _ ne
    simp [plain29,ne]

end
end CoulombR12.SelectionDetails
