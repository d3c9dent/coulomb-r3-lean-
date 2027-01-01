import CoulombR12.Exceptional.Inverse

/-! A two-time diameter estimate from the input planes of small expansion.
No enumeration or continuity of singular vectors is required. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}


def Thin (B : R3 →L[ℝ] R3) (r : ℝ) : Prop :=
  ∃ f : R3 →L[ℝ] ℝ, ∀ w, f w = 0 → ‖B w‖ ≤ r * ‖w‖

lemma common_direction (f g : R3 →L[ℝ] ℝ) :
    ∃ w, f w = 0 ∧ g w = 0 ∧ w ≠ 0 := by
  obtain ⟨w, h, hw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (f.prod g).toLinearMap)
      (by simp [Module.finrank_prod,R3]))
  change (f w,g w) = ((0,0) : ℝ × ℝ) at h
  exact ⟨w,(Prod.mk.inj h).1,(Prod.mk.inj h).2,hw⟩

lemma norm_slope {F : R3 → R3} {B : R3 →L[ℝ] R3} {v : R3}
    (hF : HasFDerivAt F B v) (w : R3) :
    Tendsto (fun r : ℝ => ‖r⁻¹ • (F (v + r • w) - F v)‖) (𝓝[≠] 0) (𝓝 ‖B w‖) := by
  have hr : HasDerivAt (fun r : ℝ => v + r • w) w 0 := by
    have ht := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    rw [one_smul] at ht
    exact ht
  have h₀ : HasFDerivAt F B (v + (0 : ℝ) • w) := by rwa [zero_smul, add_zero]
  have he : HasDerivAt (fun r : ℝ => F (v + r • w)) (B w) 0 :=
    h₀.comp_hasDerivAt (f := fun r : ℝ => v + r • w) 0 hr
  simpa only [zero_add,zero_smul,add_zero] using he.tendsto_slope_zero.norm

theorem lower_diff {F G : R3 → R3} {B D : R3 →L[ℝ] R3} {v : R3}
    (hF : HasFDerivAt F B v) (hG : HasFDerivAt G D v)
    (lower : ∀ x y, L * dist x y ≤ A * (dist (F x) (F y) + dist (G x) (G y))) (w : R3) :
    L * ‖w‖ ≤ A * (‖B w‖ + ‖D w‖) := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (((norm_slope hF w).add (norm_slope hG w)).const_mul A)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have ne : r ≠ 0 := hr
  have h := lower (v + r • w) v
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,dist_eq_norm,dist_eq_norm] at h
  rw [norm_smul,norm_smul,norm_inv,← mul_add,mul_left_comm A]
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr ne)).mpr (by rw [mul_left_comm]; exact h)

theorem thin_pair {F G : R3 → R3} {B D : R3 →L[ℝ] R3} {v : R3}
    (hF : HasFDerivAt F B v) (hG : HasFDerivAt G D v)
    (lower : ∀ x y, L * dist x y ≤ A * (dist (F x) (F y) + dist (G x) (G y)))
    (ha : 0 ≤ A) (hB : Thin B r) (hD : Thin D r) : L ≤ 2*A*r := by
  obtain ⟨f,hf⟩ := hB
  obtain ⟨g,hg⟩ := hD
  obtain ⟨w,fw,gw,ne⟩ := common_direction f g
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr ne)
  exact (lower_diff hF hG lower w).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (hf w fw) (hg w gw)) ha).trans_eq (by ring))

attribute [local irreducible] Force.go
open Local (localTime)

def velocityBlock (P : Density T) (H : Force T) (a t : ℝ) (x v : R3) :=
  fderiv ℝ (fun w : R3 => (H.go P a t (x,w)).1) v

lemma velocityBlock_deriv (P : Density T) (H : Force T) (ha : a ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (x v : R3) :
    HasFDerivAt (fun w : R3 => (H.go P a t (x,w)).1) (velocityBlock P H a t x v) v := by
  unfold velocityBlock
  simp only [H.go_eq P ha ht]
  obtain ⟨_,_,_,_,_,_,hd,_⟩ := (Window.canonical P).flow_variational_velocity ha H.int x v
  exact (hd t ht).1.differentiableAt.hasFDerivAt

theorem thin_diameter (P : Density T) (H : Force T) (ha : a ∈ Icc 0 T)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (short : |t-s| ≤ localTime P.M)
    (x v : R3) (bs : Thin (velocityBlock P H a s x v) r)
    (bt : Thin (velocityBlock P H a t x v) r) : |t-s| ≤ 2*recover P*r := by
  refine thin_pair (velocityBlock_deriv P H ha hs x v) (velocityBlock_deriv P H ha ht x v)
    ?_ (recover_pos _).le bs bt
  intro y z
  simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using
    recover_phase P H ha hs ht short (x,y) (x,z)

end Exceptional
end
end CoulombR12
