import CoulombR12.ClampedField.Threshold

/-! Uniform inverse Jacobian estimate for smooth velocity changes close to identity on the whole space. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ClampedField
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped ContDiff Interval
variable {d D K L a b c t N p Q H σ : ℝ} {x y z u v : R3}

lemma upper_inverse {f : Pair → Pair} (s : ContDiff ℝ ∞ f) (b : Bijective f)
    (v : ContDiff ℝ ∞ (invFun f)) (low : ∀ z, 1/2 < (fderiv ℝ f z).det) (z : Pair) :
    |(fderiv ℝ (invFun f) z).det| ≤ 2 := by
  let G := fderiv ℝ f (invFun f z)
  let T := fderiv ℝ (invFun f) z
  have a : HasFDerivAt (f ∘ invFun f) (G.comp T) z :=
    (((s.differentiable (by simp)) _).hasFDerivAt).comp z
      (((v.differentiable (by simp)) _).hasFDerivAt)
  have e : f ∘ invFun f = id := funext (rightInverse_invFun b.2)
  rw [e] at a
  have j := a.unique (hasFDerivAt_id (𝕜:=ℝ) z)
  have q : G.det * T.det = 1 := by
    change LinearMap.det G.toLinearMap * LinearMap.det T.toLinearMap = 1
    rw [←LinearMap.det_comp]
    change (G.comp T).det = 1
    rw [j]
    exact LinearMap.det_id
  have k : 1/2 < G.det := low _
  have u : 0 < T.det := pos_of_mul_pos_right (by linarith : 0 < G.det*T.det) (by linarith)
  rw [abs_of_pos u]
  nlinarith

theorem valid {g : Pair → Pair} (sm : ContDiff ℝ ∞ g)
    (diff : ∀ x y : Pair, ‖g x - g y‖ ≤ tolerance*‖x-y‖) :
    ValidChange (fun z => z - g z) := by
  let f := fun z => z - g z
  have c : Close g := fun x y => (diff x y).trans
    (mul_le_mul_of_nonneg_right tol_le (norm_nonneg _))
  have l : LipschitzWith ⟨tolerance,tol_pos.le⟩ g :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm,dist_eq_norm]; exact diff x y
  have b : Bijective f := bijective c
  have s : ContDiff ℝ ∞ f := contDiff_id.sub sm
  have v : ContDiff ℝ ∞ (invFun f) :=
    smooth_solution c sm id contDiff_id (rightInverse_invFun b.2)
  have p (z : Pair) : 1/2 < (fderiv ℝ f z).det := by
    have d : HasFDerivAt f (ContinuousLinearMap.id ℝ Pair - fderiv ℝ g z) z :=
      (hasFDerivAt_id _).sub (((sm.differentiable (by simp)) z).hasFDerivAt)
    rw [d.fderiv]
    exact det_pos _ (norm_fderiv_le_of_lipschitz ℝ l)
  refine ⟨s,b,v,?_,p,upper_inverse s b v p⟩
  intro x y
  have a : x-y = (f x-f y) + (g x-g y) := by unfold f;abel
  have r := (congrArg norm a).le.trans (norm_add_le _ _)
  change ‖x-y‖ ≤ 2*‖f x-f y‖
  linarith only [r,c x y]

end
end CoulombR12.ClampedField
