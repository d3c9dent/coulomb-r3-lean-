import CoulombR12.Critical.Null

/-! At the threshold every normalized response has rank at least two. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Critical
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
open Directional
variable {U : ℝ} {Q : Density U} {u : ℝ → R3}
attribute [local irreducible] Density.J m

open Exceptional (blockB)
open RankTest (matrix)
open Shooting (rank)

lemma rank_of_plane (A : R3 →L[ℝ] R3) (x : R3)
    (h : ∀ v : R3, A v = 0 → ⟪x,v⟫ = 0 → v = 0) : 2 ≤ rank A := by
  let L := A.toLinearMap
  let l := (innerSL ℝ x).toLinearMap.comp L.ker.subtype
  have i : Injective l := by
    intro v w e
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h
    · change L _ = 0
      rw [map_sub,LinearMap.mem_ker.mp v.property,LinearMap.mem_ker.mp w.property,sub_zero]
    rw [inner_sub_right]
    exact sub_eq_zero.mpr e
  have m := l.range.finrank_le
  rw [LinearMap.finrank_range_of_inj i,Module.finrank_self] at m
  have k := L.finrank_range_add_finrank_ker
  rw [show Module.finrank ℝ R3 = 3 by simp [R3] ] at k
  change 2 ≤ Module.finrank ℝ L.range
  omega

/-- No scalar ground-state assumption is needed. Equality in the radial
comparison singles out at most one initial direction. -/
theorem rank_at (h : Gap P) (sT : S ≤ T) (q : Nonnegative P S)
    (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S) (ab : a ≤ b) (z : PhasePoint) :
    2 ≤ rank (matrix P a b z) := by
  have a' := Icc_subset_Icc_right sT ha
  have b' := Icc_subset_Icc_right sT hb
  rcases ab.eq_or_lt with e|e
  · subst b
    rw [RankTest.matrix_self P a',RankTest.id_rank]
    decide
  rw [RankTest.matrix_rank P a' b' e.ne']
  rcases lt_or_ge (b-a) S with k|k
  · rw [RankTest.rank_injective _ (Variation.injective ha.1 e hb.2 sT q k z)]
    decide
  obtain rfl : a = 0 := by linarith [ha.1,hb.2]
  obtain rfl : b = S := by linarith [hb.2]
  apply rank_of_plane _ z.1
  intro v hv j
  by_contra n
  exact (h _ _ n j).ne (initial e sT q hv)

end
end CoulombR12.Critical
