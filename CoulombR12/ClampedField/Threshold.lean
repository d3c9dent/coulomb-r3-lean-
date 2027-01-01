import CoulombR12.ClampedField.Integral

/-! One dimension-dependent threshold controls every change of the two velocities. The inverse is defined on the whole pair space. -/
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

abbrev Pair := R3 × R3

theorem tolerance_exists :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ G : Pair →L[ℝ] Pair, ‖G‖ ≤ δ →
      1/2 < (ContinuousLinearMap.id ℝ Pair - G).det := by
  let F : (Pair →L[ℝ] Pair) → ℝ := fun G => (ContinuousLinearMap.id ℝ Pair - G).det
  have j : Continuous F := ContinuousLinearMap.continuous_det.comp
    (continuous_const.sub continuous_id)
  have l : 1/2 < F 0 := by
    unfold F
    rw [sub_zero]
    change 1/2 < LinearMap.det (LinearMap.id : Pair →ₗ[ℝ] Pair)
    norm_num
  obtain ⟨ε,p,b⟩ := Metric.mem_nhds_iff.mp (j.continuousAt (lt_mem_nhds l))
  refine ⟨min (ε/2) (1/2),by positivity,min_le_right ..,?_⟩
  intro G h
  apply b
  rw [Metric.mem_ball,dist_zero_right]
  exact (h.trans (min_le_left ..)).trans_lt (by linarith)

def tolerance : ℝ := tolerance_exists.choose

theorem tol_pos : 0 < tolerance := tolerance_exists.choose_spec.1
theorem tol_le : tolerance ≤ 1/2 := tolerance_exists.choose_spec.2.1
theorem det_pos (G : Pair →L[ℝ] Pair) (h : ‖G‖ ≤ tolerance) :
    1/2 < (ContinuousLinearMap.id ℝ Pair - G).det :=
  tolerance_exists.choose_spec.2.2 G h

structure ValidChange (f : Pair → Pair) : Prop where
  smooth : ContDiff ℝ ∞ f
  bij : Bijective f
  smooth_inverse : ContDiff ℝ ∞ (invFun f)
  reverse : ∀ x y : Pair, ‖x-y‖ ≤ 2*‖f x-f y‖
  lower : ∀ z, 1/2 < (fderiv ℝ f z).det
  upper : ∀ z, |(fderiv ℝ (invFun f) z).det| ≤ 2

end
end CoulombR12.ClampedField
