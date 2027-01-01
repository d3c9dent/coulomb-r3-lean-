import CoulombR12.Critical.Rank

/-! Ordered singular values and the orthonormal expansion of the image norm. -/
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
abbrev Mat := R3 →L[ℝ] R3
variable {A B : Mat}
set_option synthInstance.maxSize 8192

theorem dim : Module.finrank ℝ R3 = 3 := by simp [R3]

def basis (A : Mat) := A.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis dim
def sigma (A : Mat) (i : ℕ) := A.toLinearMap.singularValues i

lemma nn (A : Mat) (i : ℕ) : 0 ≤ sigma A i :=
  A.toLinearMap.singularValues_nonneg i

theorem positive (A : Mat) : 0 < sigma A 1 ↔ 2 ≤ rank A :=
  A.toLinearMap.singularValues_pos_iff_lt_finrank_range

theorem order (A : Mat) : Antitone (sigma A) :=
  A.toLinearMap.singularValues_antitone

lemma coeff (A : Mat) (v : R3) (i : Fin 3) :
    ⟪basis A i,LinearMap.adjoint A.toLinearMap (A v)⟫ =
      sigma A i.val ^ 2 * ⟪basis A i,v⟫ := by
  have j := A.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply dim v i
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,
    ← A.toLinearMap.sq_singularValues_fin dim] at j
  exact j

lemma energy (A : Mat) (v : R3) :
    ‖A v‖^2 = ∑ i : Fin 3, sigma A i.val ^ 2 * ⟪basis A i,v⟫^2 := by
  let L := A.toLinearMap
  change ‖L v‖^2 = _
  rw [← real_inner_self_eq_norm_sq,← LinearMap.adjoint_inner_right,
    ← (basis A).sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (basis A i) v]
  have q := coeff A v i
  change ⟪basis A i,LinearMap.adjoint L (L v)⟫ = _ at q
  rw [q]
  ring

lemma parseval (A : Mat) (v : R3) :
    ‖v‖^2 = ∑ i : Fin 3, ⟪basis A i,v⟫^2 := by
  simpa only [Real.norm_eq_abs,sq_abs] using ((basis A).sum_sq_norm_inner_right v).symm

end
end CoulombR12.Singular
