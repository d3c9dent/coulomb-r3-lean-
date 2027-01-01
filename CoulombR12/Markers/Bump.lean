import CoulombR12.Markers.Pattern

/-! A smooth nonnegative function with the required central and satellite projections. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Markers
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
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
open Exceptional (axis axis_norm)
variable {I J : Initial} {p f g : PhasePoint → ℝ} {U : R3 ≃ᵢ R3} {i j : Fin 4}
  {π : PhasePoint → R3}
set_option synthInstance.maxSize 8192

def bump (c : R3) (R : ℝ) (x : R3) := expNegInvGlue (R^2-‖x-c‖^2)
def product (c : R3) (R : ℝ) (z : PhasePoint) := bump c R z.1 * bump c R z.2

lemma smooth (c : R3) (R : ℝ) : ContDiff ℝ ∞ (product c R) := by
  have k : ContDiff ℝ ∞ (bump c R) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub
      ((contDiff_id.sub contDiff_const).norm_sq (𝕜:=ℝ)))
  exact (k.comp contDiff_fst).mul (k.comp contDiff_snd)

lemma nn (c : R3) (R : ℝ) (z : PhasePoint) : 0 ≤ product c R z :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

lemma inside (h : x ∈ ball y R) : 0 < product y R (x,x) := by
  rw [mem_ball,dist_eq_norm] at h
  have k : 0 < bump y R x :=
    expNegInvGlue.pos_of_pos (sub_pos.mpr (pow_lt_pow_left₀ h (norm_nonneg _) (by decide)))
  exact mul_pos k k

lemma outside (rn : 0 ≤ R) (h : product x R z ≠ 0) :
    z.1 ∈ closedBall x R ∧ z.2 ∈ closedBall x R := by
  have e (w : R3) (n : bump x R w ≠ 0) : w ∈ closedBall x R := by
    rw [mem_closedBall,dist_eq_norm]
    by_contra! k
    exact n (expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ rn k.le 2)))
  exact ⟨e _ (left_ne_zero_of_mul h),e _ (right_ne_zero_of_mul h)⟩

def raw (R : ℝ) (z : PhasePoint) := product 0 (4*R) z + ∑ i, product (center R i) R z

lemma regular (R : ℝ) : ContDiff ℝ ∞ (raw R) :=
  (smooth _ _).add (ContDiff.sum fun _ _ => smooth _ _)

lemma nonnegative (R : ℝ) (z : PhasePoint) : 0 ≤ raw R z :=
  add_nonneg (nn ..) (Finset.sum_nonneg fun _ _ => nn ..)

lemma pattern (rp : 0 < R) : Pattern (raw R) R := by
  constructor
  · intro z nz
    by_cases h : product 0 (4*R) z = 0
    · rw [raw,h,zero_add] at nz
      obtain ⟨i,_,p⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
      have v := outside rp.le p
      exact ⟨Or.inr (mem_iUnion.mpr ⟨i,v.1⟩),Or.inr (mem_iUnion.mpr ⟨i,v.2⟩)⟩
    have v := outside (by positivity) h
    exact ⟨Or.inl v.1,Or.inl v.2⟩
  · intro x e
    exact add_pos_of_pos_of_nonneg (inside (mem_ball_zero_iff.mpr e))
      (Finset.sum_nonneg fun _ _ => nn ..)
  intro i x e
  exact add_pos_of_nonneg_of_pos (nn ..)
    (Finset.sum_pos' (fun _ _ => nn ..) ⟨i,Finset.mem_univ _,inside e⟩)

lemma compact (rp : 0 < R) : HasCompactSupport (raw R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:PhasePoint) (81*R))
    (fun _ hz => mem_closedBall_zero_iff.mpr ((pattern rp).supported rp _ hz))

end
end CoulombR12.Markers
