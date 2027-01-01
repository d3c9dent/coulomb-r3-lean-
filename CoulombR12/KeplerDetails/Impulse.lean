import CoulombR12.KeplerDetails.Convexity

/-! Endpoint impulse estimate on an arbitrary subinterval obtained by integrating the radial acceleration. This keeps the two endpoint speeds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.KeplerDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval
variable {K : KeplerSolution} {N C Q H T a b t u p c m L : ℝ}
set_option synthInstance.maxSize 8192

lemma speed_cont (K : KeplerSolution) : ContinuousOn (speed K) (Icc 0 K.T) :=
  (K.hz_cont.inner (𝕜:=ℝ) K.hv_cont).div K.hz_cont.norm
    (fun s hs => (K.hz_pos s hs).ne')

lemma accel_cont (K : KeplerSolution) : ContinuousOn (accel K) (Icc 0 K.T) := by
  have g : ContinuousOn (force K) (Icc 0 K.T) := (continuousOn_const (c:=(2:ℝ)/K.N)).smul K.coulombK_z_cont
  have r := K.hz_cont.norm
  have d := K.hz_cont.inner (𝕜:=ℝ) K.hv_cont
  exact (((((K.hv_cont.norm.pow 2).mul (r.pow 2)).sub (d.pow 2)).div
    (r.pow 3) (fun s hs => pow_ne_zero _ (K.hz_pos s hs).ne')).add
      ((K.hz_cont.inner (𝕜:=ℝ) g).div r (fun s hs => (K.hz_pos s hs).ne')))

lemma radial_velocity (ht : t ∈ Icc 0 K.T) : |speed K t| ≤ ‖K.v t‖ := by
  have rp := K.hz_pos t ht
  rw [speed,abs_div,abs_of_pos rp,div_le_iff₀ rp,mul_comm]
  exact abs_real_inner_le_norm _ _

theorem impulse (ha : a ∈ Icc 0 K.T) (hb : b ∈ Icc 0 K.T) (ab : a ≤ b) :
    2 * (∫ s in a..b, (K.N * ‖K.z s‖^2)⁻¹) ≤ speed K b - speed K a ∧
    speed K b - speed K a ≤ ‖K.v b‖ + ‖K.v a‖ := by
  have sub := Icc_subset_Icc ha.1 hb.2
  have cg : ContinuousOn (fun s => 2 * (K.N * ‖K.z s‖^2)⁻¹) (Icc a b) :=
    continuousOn_const.mul ((continuousOn_const.mul ((K.hz_cont.norm.mono sub).pow 2)).inv₀
      fun s hs => (mul_pos K.hN (pow_pos (K.hz_pos s (sub hs)) _)).ne')
  have int := ((accel_cont K).mono (show uIcc a b ⊆ Icc 0 K.T by rwa [uIcc_of_le ab])).intervalIntegrable
    (μ:=volume)
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab
    ((speed_cont K).mono sub) (fun s hs => second (Ioo_subset_Ioo ha.1 hb.2 hs)) int
  constructor
  · rw [←intervalIntegral.integral_const_mul,←d]
    exact intervalIntegral.integral_mono_on ab
      (cg.mono (by rw [uIcc_of_le ab])).intervalIntegrable int (fun s hs => convex (sub hs))
  · exact sub_le_iff_le_add.mpr (by
      linarith [(le_abs_self _).trans (radial_velocity hb),(neg_le_abs _).trans (radial_velocity ha)])

end
end CoulombR12.KeplerDetails
