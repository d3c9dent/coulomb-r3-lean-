import CoulombR12.RadialExample.Tent

/-! Explicit rotation invariant smooth probability with an angular momentum gap. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RadialExample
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
open Isometries (Invariant)
open Angular (spin Separated)
open Exceptional (axis axis_norm)
open Directional (Arc score integrand m)
open Radial (Inside)
variable {I : Initial} {f u : ℝ → R3}
set_option synthInstance.maxSize 8192

/-- A compact smooth seed with squared angular momentum greater than one
wherever the density is nonzero. -/
def seed (z : PhasePoint) :=
  expNegInvGlue (9 - (‖z.1‖^2+‖z.2‖^2)) * expNegInvGlue (spin z - 1)

lemma smooth : ContDiff ℝ ∞ seed := by
  have a : ContDiff ℝ ∞ (fun z : PhasePoint => ‖z.1‖^2) := contDiff_fst.norm_sq (𝕜:=ℝ)
  have b : ContDiff ℝ ∞ (fun z : PhasePoint => ‖z.2‖^2) := contDiff_snd.norm_sq (𝕜:=ℝ)
  have c : ContDiff ℝ ∞ (fun z : PhasePoint => ⟪z.1,z.2⟫) :=
    contDiff_fst.inner ℝ contDiff_snd
  have e : ContDiff ℝ ∞ spin := (a.mul b).sub (c.pow 2)
  exact (expNegInvGlue.contDiff.comp (contDiff_const.sub (a.add b))).mul
    (expNegInvGlue.contDiff.comp (e.sub contDiff_const))

lemma nn (z : PhasePoint) : 0 ≤ seed z :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

lemma separates : Separated seed := by
  intro z hz
  by_contra! h
  exact hz (by rw [seed,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h.le),mul_zero])

lemma compact : HasCompactSupport seed := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:PhasePoint) 3)
  intro z hz
  have p : ‖z.1‖^2+‖z.2‖^2 < 9 := by
    by_contra! h
    exact hz (by rw [seed,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h),zero_mul])
  rw [mem_closedBall_zero_iff,Prod.norm_def]
  exact max_le (by nlinarith [sq_nonneg ‖z.2‖]) (by nlinarith [sq_nonneg ‖z.1‖])

lemma symmetric : Invariant seed := by
  intro U z
  simp only [seed,spin,Isometries.act,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.inner_map_map]

lemma positive : 0 < ∫ z, seed z := by
  apply smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero compact nn
    (x:=((2:ℝ) • axis 0,(2:ℝ) • axis 1))
  have e : ⟪axis 0,axis 1⟫ = 0 := by
    rw [axis,EuclideanSpace.basisFun_inner,axis]
    simp
  apply ne_of_gt
  apply mul_pos <;> apply expNegInvGlue.pos_of_pos
  · norm_num [norm_smul]
  norm_num [spin,norm_smul,real_inner_smul_left,real_inner_smul_right,e]

def datum : Initial where
  p z := (∫ w, seed w)⁻¹ * seed z
  compact := compact.mono fun z hz k =>
    hz (show (∫ w,seed w)⁻¹ * seed z = 0 by rw [show seed z = 0 from k,mul_zero])
  smooth := contDiff_const.mul smooth
  nn z := mul_nonneg (inv_pos.mpr positive).le (nn z)
  prob := CoulombR3.Section4.Main.probability_of_mass
    (fun z => mul_nonneg (inv_pos.mpr positive).le (nn z))
    (by rw [integral_const_mul,inv_mul_cancel₀ positive.ne'])

theorem valid : Invariant datum.p ∧ Separated datum.p := by
  refine ⟨fun U z => ?_,fun z hz => separates z (fun e => hz ?_)⟩
  · exact congrArg ((∫ w,seed w)⁻¹ * ·) (symmetric U z)
  change (∫ w,seed w)⁻¹ * seed z = 0
  rw [e,mul_zero]

end
end CoulombR12.RadialExample
