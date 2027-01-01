import CoulombR12.Singular.Planes
import CoulombR12.Exceptional.Theorem

/-! The actual second singular value for three by five matrices, in decreasing order. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Rectangular
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
open Exceptional Returns
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

/-- Velocity, launch time and observation time with their Euclidean norm. -/
abbrev PairTime := WithLp 2 (ℝ × ℝ)
abbrev Five := WithLp 2 (R3 × PairTime)
abbrev Matrix := Five →L[ℝ] R3
variable {A B : Matrix} {h : Five}

theorem dim : Module.finrank ℝ Five = 5 := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ R3 PairTime).toLinearEquiv.finrank_eq,
    Module.finrank_prod,(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toLinearEquiv.finrank_eq,
    Module.finrank_prod,Module.finrank_self]
  simp [R3]

def basis (A : Matrix) := A.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis dim
def sigma (A : Matrix) (i : ℕ) := A.toLinearMap.singularValues i

lemma nn (A : Matrix) (i : ℕ) : 0 ≤ sigma A i :=
  A.toLinearMap.singularValues_nonneg i

theorem order (A : Matrix) : Antitone (sigma A) :=
  A.toLinearMap.singularValues_antitone

lemma coeff (A : Matrix) (v : Five) (i : Fin 5) :
    ⟪basis A i,LinearMap.adjoint A.toLinearMap (A v)⟫ =
      sigma A i.val ^ 2 * ⟪basis A i,v⟫ := by
  have j := A.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply dim v i
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,
    ← A.toLinearMap.sq_singularValues_fin dim] at j
  exact j

lemma energy (A : Matrix) (v : Five) :
    ‖A v‖^2 = ∑ i : Fin 5, sigma A i.val ^ 2 * ⟪basis A i,v⟫^2 := by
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

lemma parseval (A : Matrix) (v : Five) :
    ‖v‖^2 = ∑ i : Fin 5, ⟪basis A i,v⟫^2 := by
  simpa only [Real.norm_eq_abs,sq_abs] using ((basis A).sum_sq_norm_inner_right v).symm


theorem small_plane (A : Matrix) {h₀ : Five} (h : ⟪basis A 0,h₀⟫ = 0) : ‖A h₀‖ ≤ sigma A 1*‖h₀‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (nn A 1) (norm_nonneg _))
  rw [mul_pow,energy A,parseval A,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases e : i = 0
  · simp [e,h]
  have g : 1 ≤ i.val := by omega
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nn A _) (order A g) _) (sq_nonneg _)

theorem leading (A : Matrix) (h : Five) (h₂ : ⟪basis A 2,h⟫ = 0)
    (h₃ : ⟪basis A 3,h⟫ = 0) (h₄ : ⟪basis A 4,h⟫ = 0) : sigma A 1*‖h‖ ≤ ‖A h‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,energy A,parseval A,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases e : i.val ≤ 1
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nn A _) (order A e) _) (sq_nonneg _)
  have : i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl|rfl|rfl <;> simp [h₂,h₃,h₄]

/-- Every hyperplane meets the top two-dimensional singular subspace. -/
theorem crosses (A : Matrix) (f : Five →L[ℝ] ℝ) :
    ∃ h : Five, h ≠ 0 ∧ f h = 0 ∧ sigma A 1*‖h‖ ≤ ‖A h‖ := by
  let L := f.toLinearMap.prod ((innerSL ℝ (basis A 2)).toLinearMap.prod
    ((innerSL ℝ (basis A 3)).toLinearMap.prod (innerSL ℝ (basis A 4)).toLinearMap))
  have k := L.finrank_range_add_finrank_ker
  rw [dim] at k
  have j := L.range.finrank_le
  simp only [Module.finrank_prod,Module.finrank_self] at j
  have m : 0 < Module.finrank ℝ L.ker := by omega
  obtain ⟨v,h⟩ := Module.finrank_pos_iff_exists_ne_zero.mp m
  have i : L v = 0 := LinearMap.mem_ker.mp v.property
  exact ⟨v,fun e => h (Subtype.ext e),congrArg Prod.fst i,leading A _
    (congrArg (fun z => z.2.1) i) (congrArg (fun z => z.2.2.1) i)
    (congrArg (fun z => z.2.2.2) i)⟩

theorem change_le (A B : Matrix) : sigma A 1 - sigma B 1 ≤ ‖A-B‖ := by
  obtain ⟨v,n,k,h⟩ := crosses A (innerSL ℝ (basis B 0))
  have g := h.trans ((norm_le_norm_sub_add (A v) (B v)).trans
    (add_le_add ((A-B).le_opNorm v) (small_plane B k)))
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr n)
  linarith only [g]

theorem lipschitz (A B : Matrix) : |sigma A 1 - sigma B 1| ≤ ‖A-B‖ := by
  have e := change_le B A
  rw [norm_sub_rev] at e
  exact abs_le.mpr ⟨by linarith,change_le _ _⟩

theorem continuous_second : Continuous (fun A : Matrix => sigma A 1) :=
  LipschitzWith.continuous (K:=1) (LipschitzWith.of_dist_le_mul fun A B => by
    rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul]
    exact lipschitz A B)


end
end CoulombR12.Rectangular
