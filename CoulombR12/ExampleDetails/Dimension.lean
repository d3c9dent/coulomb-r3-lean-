import CoulombR12.ExampleDetails.Mode
import CoulombR12.Critical.Rank

/-! At any time there is at most one adverse eigendirection. At criticality an initial null vector already attains the adverse form. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExampleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move Density.J selfField
set_option synthInstance.maxSize 8192

open Directional (Nonnegative)
open Exceptional (blockB)
open Isometries (Invariant)

lemma nullity (A : R3 →L[ℝ] R3) (r : 2 ≤ Shooting.rank A) :
    Module.finrank ℝ A.toLinearMap.ker ≤ 1 := by
  have e := A.toLinearMap.finrank_range_add_finrank_ker
  rw [show Module.finrank ℝ R3 = 3 by simp [R3] ] at e
  unfold Shooting.rank at r
  omega

theorem eigenspace (P : Density T) (ht : t ∈ Icc 0 T)
    (h : Invariant (P.f t)) (x : R3) :
    Module.finrank ℝ (P.J t x + kappa P t • ContinuousLinearMap.id ℝ R3).toLinearMap.ker ≤ 1 := by
  apply nullity
  apply Critical.rank_of_plane _ x
  intro v hv p
  by_contra n
  have k := Radial.tangent ht h p
  change 0 ≤ ⟪v,P.J t x v⟫ at k
  change P.J t x v + kappa P t • v = 0 at hv
  rw [eq_neg_of_add_eq_zero_left hv,inner_neg_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq] at k
  exact (neg_neg_of_pos (mul_pos (kappa_pos P ht h)
    (pow_pos (norm_pos_iff.mpr n) 2))).not_ge k

/-- A nonzero element of the kernel forces the two endpoints of the flight.
The dimension bound also includes flights with a trivial kernel. -/
theorem shooting_kernel (P : Density T) (h : Invariant (P.f 0)) (a₀ : 0 ≤ a)
    (ab : a < b) (bs : b ≤ S) (st : S ≤ T) (q : Nonnegative P S) (z : PhasePoint) :
    Module.finrank ℝ (blockB P a b z).toLinearMap.ker ≤ 1 ∧
    (∀ v : R3, v ≠ 0 → blockB P a b z v = 0 → a = 0 ∧ b = S) := by
  have id : ∀ v : R3, v ≠ 0 → blockB P a b z v = 0 → a = 0 ∧ b = S := by
    intro v n k
    have l : S ≤ b-a := le_of_not_gt fun lt =>
      n (Variation.injective a₀ ab bs st q lt z (k.trans (map_zero _).symm))
    constructor <;> linarith
  refine ⟨nullity _ (Critical.rank_of_plane _ z.1 ?_),id⟩
  intro v k p
  by_contra n
  obtain ⟨rfl,rfl⟩ := id v n k
  have ht : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr (ab.le.trans st)
  have g := Critical.initial ab st q k
  rw [radial_form P ht h] at g
  exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (kappa_pos P ht h))
    (pow_pos (norm_pos_iff.mpr n) 2)).not_ge
    ((Radial.tangent ht h p).trans_eq g.symm)

end
end CoulombR12.ExampleDetails
