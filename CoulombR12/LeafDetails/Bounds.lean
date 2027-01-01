import CoulombR12.LeafDetails.Pair

/-! Both bounds on the vector fields, with the sum of the two local suprema retained. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.LeafDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}
open PolyDetails
variable {i : Fin k} {g : ℝ}

theorem speed (hk : 0 < k) (ap : 0 < a) (x : t ∈ X.J) (y : t ∈ Y.J)
    (b₁ : ‖X.g i t‖ ≤ b) (b₂ : ‖Y.g i t‖ ≤ b) :
    ‖X.v i t-Y.v i t‖ / a ≤ (leafW hk X Y a t + 2*b)/a := by
  rw [X.hv_eq i t x,Y.hv_eq i t y,add_sub_add_comm]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add (norm_u_sub_le_leafW hk X Y ap t i) ((norm_sub_le _ _).trans ?_))) ap.le
  linarith

theorem acceleration (hk : 0 < k) (hn : X.N = Y.N) (hcls : X.cls = Y.cls)
    (ap : 0 < a) (sub : Icc c d ⊆ X.J) (sub' : Icc c d ⊆ Y.J)
    (ht : t ∈ Icc c d)
    (lip : ‖X.F i t - Y.F i t‖ ≤ X.L₀ * ‖X.x i t-Y.x i t‖) :
    ‖X.uDeriv i t - Y.uDeriv i t‖ ≤
      8*a*(scaleB X.toGroupSystem c d + scaleB Y.toGroupSystem c d)*leafW hk X Y a t := by
  let W := leafW hk X Y a t
  have wp := leafW_nonneg hk X Y ap t
  let U := ∑ j ∈ X.partners i, cube X.toGroupSystem t i j
  let V := ∑ j ∈ Y.partners i, cube Y.toGroupSystem t i j
  have eq : Y.partners i = X.partners i := by simp [GroupSystem.partners,hcls]
  let K := fun j => X.N⁻¹ • (coulombK (X.x i t-X.x j t) - coulombK (Y.x i t-Y.x j t))
  have r : ‖∑ j ∈ X.partners i, K j‖ ≤ 4*a*W*(U+V) := by
    unfold U V
    rw [eq,←Finset.sum_add_distrib,Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j h =>
      pair hk hn hcls ap sub sub' ht (X.mem_partners.mp h))
  have e : X.uDeriv i t-Y.uDeriv i t = (∑ j ∈ X.partners i, K j) + (X.F i t-Y.F i t) := by
    unfold GroupSystem.uDeriv K
    rw [←hn,eq,X.hB_zero,Y.hB_zero,add_zero,add_zero,←Finset.smul_sum,Finset.sum_sub_distrib,smul_sub]
    abel
  have g : U+V+X.L₀/4 ≤ 2*(scaleB X.toGroupSystem c d + scaleB Y.toGroupSystem c d) := by
    have u : U+X.L₀ ≤ 2*scaleB X.toGroupSystem c d := row sub ht i
    have v : V+Y.L₀ ≤ 2*scaleB Y.toGroupSystem c d := row sub' ht i
    linarith [X.hL₀,Y.hL₀]
  rw [e]
  calc
    _ ≤ 4*a*W*(U+V)+X.L₀*(a*W) :=
      (norm_add_le _ _).trans (add_le_add r (lip.trans
        (mul_le_mul_of_nonneg_left (norm_x_sub_le_leafW hk X Y ap t i) X.hL₀)))
    _ = 4*a*W*(U+V+X.L₀/4) := by ring
    _ ≤ 4*a*W*(2*(scaleB X.toGroupSystem c d + scaleB Y.toGroupSystem c d)) :=
      mul_le_mul_of_nonneg_left g (by unfold W; positivity)
    _ = _ := by unfold W; ring

end
end CoulombR12.LeafDetails
