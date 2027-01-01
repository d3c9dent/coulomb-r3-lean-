import CoulombR12.Singular.Basis

/-! Operator norm stability of the second singular value, via two intersecting planes. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Singular
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open Shooting (rank)
set_option synthInstance.maxSize 8192

theorem small_plane (A : Mat) (h : ⟪basis A 0,v⟫ = 0) : ‖A v‖ ≤ sigma A 1*‖v‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (nn A 1) (norm_nonneg _))
  rw [mul_pow,energy A,parseval A,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases e : i = 0
  · simp [e,h]
  have g : 1 ≤ i.val := by omega
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nn A _) (order A g) _) (sq_nonneg _)

theorem large_plane (A : Mat) (h : ⟪basis A 2,v⟫ = 0) : sigma A 1*‖v‖ ≤ ‖A v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,energy A,parseval A,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases e : i = 2
  · simp [e,h]
  have g : i.val ≤ 1 := by omega
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nn A _) (order A g) _) (sq_nonneg _)

theorem common (x y : R3) : ∃ v : R3, v ≠ 0 ∧ ⟪x,v⟫ = 0 ∧ ⟪y,v⟫ = 0 := by
  let L := (innerSL ℝ x).toLinearMap.prod (innerSL ℝ y).toLinearMap
  have k := L.finrank_range_add_finrank_ker
  rw [dim] at k
  have j := L.range.finrank_le
  rw [Module.finrank_prod,Module.finrank_self] at j
  have m : 0 < Module.finrank ℝ L.ker := by omega
  obtain ⟨v,h⟩ := Module.finrank_pos_iff_exists_ne_zero.mp m
  have i : L v = 0 := LinearMap.mem_ker.mp v.property
  exact ⟨v,fun e => h (Subtype.ext e),congrArg Prod.fst i,congrArg Prod.snd i⟩

theorem change_le (A B : Mat) : sigma A 1 - sigma B 1 ≤ ‖A-B‖ := by
  obtain ⟨v,n,h,k⟩ := common (basis A 2) (basis B 0)
  have g := (large_plane A h).trans ((norm_le_norm_sub_add (A v) (B v)).trans
    (add_le_add ((A-B).le_opNorm v) (small_plane B k)))
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr n)
  linarith only [g]

theorem lipschitz (A B : Mat) : |sigma A 1 - sigma B 1| ≤ ‖A-B‖ := by
  have e := change_le B A
  rw [norm_sub_rev] at e
  exact abs_le.mpr ⟨by linarith,change_le _ _⟩

theorem continuous_second : Continuous (fun A => sigma A 1) :=
  LipschitzWith.continuous (K:=1) (LipschitzWith.of_dist_le_mul fun A B => by
    rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul]
    exact lipschitz A B)

end
end CoulombR12.Singular
