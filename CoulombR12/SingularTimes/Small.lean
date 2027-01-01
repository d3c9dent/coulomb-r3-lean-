import CoulombR12.Singular.Planes

/-! A single least direction or a common direction for two small second singular values. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingularTimes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval
open Singular (Mat sigma basis)
variable {a b c d q r s t L H C K T δ : ℝ} {x y u v : R3} {J E : Set ℝ}
  {B V : ℝ → Mat}
set_option synthInstance.maxSize 8192

/-- Any unit input with small image is usable. No choice of singular
basis along the time interval is made. -/
def Small (B : Mat) (r : ℝ) (u : R3) : Prop := ‖u‖ = 1 ∧ ‖B u‖ ≤ r

lemma minimum (A : Mat) (h : sigma A 2 ≤ r) : ∃ u, Small A r u := by
  let x := basis A 2
  have u : ‖x‖ = 1 := (basis A).norm_eq_one _
  refine ⟨x,u,le_trans ?_ h⟩
  apply le_of_sq_le_sq _ (Singular.nn A 2)
  let L := A.toLinearMap
  change ‖L x‖^2 ≤ _
  rw [← real_inner_self_eq_norm_sq,← LinearMap.adjoint_inner_right]
  have c := Singular.coeff A x 2
  change ⟪x,LinearMap.adjoint L (L x)⟫ = sigma A 2 ^ 2 * ⟪x,x⟫ at c
  rw [c,real_inner_self_eq_norm_sq,u,one_pow,mul_one]

lemma shared (A D : Mat) (h : sigma A 1 ≤ r) (k : sigma D 1 ≤ r) :
    ∃ u, Small A r u ∧ Small D r u := by
  obtain ⟨v,n,ha,hd⟩ := Singular.common (basis A 0) (basis D 0)
  let u := ‖v‖⁻¹ • v
  have e : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr n)]
  refine ⟨u,⟨e,?_⟩,e,?_⟩
  · exact (Singular.small_plane A (v:=u) (by unfold u;rw [real_inner_smul_right,ha,mul_zero])).trans
      (by rw [e,mul_one];exact h)
  exact (Singular.small_plane D (v:=u) (by unfold u;rw [real_inner_smul_right,hd,mul_zero])).trans
    (by rw [e,mul_one];exact k)

end
end CoulombR12.SingularTimes
