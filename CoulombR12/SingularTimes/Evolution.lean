import CoulombR12.SingularTimes.Blocks

/-! Energy and pointwise evolution equations for the actual derivative blocks, including a translated crossing. -/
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

variable {F : RoughSpatialField}

theorem energy (sym : ∀ r ∈ Icc a b, ∀ z x y, ⟪F.spatial r z x,y⟫ = ⟪x,F.spatial r z y⟫)
    (k : RoughActualCut F a b) (v : R3) (ht : t ∈ Icc a b) (x y : R3) :
    let D := Real.exp (max 1 F.lip*(b-a)) ^ 2
    let M := response k v t
    let P := speed k v t
    D⁻¹ ^ 2 * ‖x‖^2 ≤ ‖M x‖^2 + ‖P x‖^2 ∧
    ‖M x‖^2 + ‖P x‖^2 ≤ 2 * D^2 * ‖x‖^2 ∧ ⟪M x,P y⟫ = ⟪P x,M y⟫ := by
  have d (t) (m : t ∈ Icc a b) :
      HasFDerivAt (fun u => (k.parent u t).1) (response k v t) v ∧
      HasFDerivAt (fun u => (k.parent u t).2) (speed k v t) v := by
    obtain ⟨_,_,_,_,d,_⟩ := k.parent_variational v
    exact ⟨(d t m).1.differentiableAt.hasFDerivAt,(d t m).2.differentiableAt.hasFDerivAt⟩
  obtain ⟨up,_,lb,sp⟩ := k.parent_response_bounds v sym _ _ d
  have f {U : Mat} {A : ℝ} (m : ‖U‖ ≤ A) : ‖U x‖^2 ≤ A^2 * ‖x‖^2 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right m (norm_nonneg _))) 2
  exact ⟨lb t ht x,by linarith only [f (up t ht).1,f (up t ht).2],sp t ht x y⟩

theorem evolution (k : RoughActualCut F a b) (v : R3) (ht : t ∈ interior (Icc a b))
    (hc : ContinuousAt (fun r => F.spatial r (k.parent v r).1) t) :
    HasDerivAt (response k v) (speed k v t) t ∧
    HasDerivAt (speed k v) ((F.spatial t (k.parent v t).1).comp (response k v t)) t := by
  obtain ⟨M,P,_,_,hd,eq⟩ := k.parent_variational v
  have i : response k v =ᶠ[𝓝 t] M := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with r m using (hd r m).1.fderiv
  have j : speed k v =ᶠ[𝓝 t] P := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with r m using (hd r m).2.fderiv
  rw [i.eq_of_nhds,j.eq_of_nhds]
  exact ⟨(eq t ht hc).1.congr_of_eventuallyEq i,(eq t ht hc).2.congr_of_eventuallyEq j⟩

end
end CoulombR12.SingularTimes
