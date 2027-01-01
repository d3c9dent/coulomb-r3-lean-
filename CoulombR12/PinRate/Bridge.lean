import CoulombR12.PinRate.Dimensions

/-! A joint spatial and velocity density bound for a restored bridge, including zero velocity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PinRate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
open CoulombR3.Section3 CoulombR3.Section2.Background
open TreeVolume (pre free bridge bridgeScale bridgeReach spanR infR boundsR)
open RelativeDate (width scale)
open KeplerVolume (Sample)
open Coordinates.Range (Branch)
open Volume (paired tagged laws)
open FirstEquality (power power_plus power_le)
attribute [local irreducible] Density.move
variable {n : ℕ} {N T a c R p q Q v τ C d L M : ℝ} {z : PhasePoint} {u : RoughPin}
    {B : VlasovBackground} {F : FlowData a T} {A : Graph.Settings}
    {w : Coordinates.Range} {cal : Calibration B} {H : Full n}
    {br : Branch H} {j : TreeVolume.Ed br} {J : Set (Sym2 (Fin n))}
    {sh : Volume.Shell br} {Y : Set Sample} {K : ℝ≥0∞}
    {W : Returns.Weights} {S : Returns.Threshold W (Initial.law F.extended)}
    {U : Returns.Force T} {o : Bool}

lemma floor (nn : 1 ≤ N) (vp : 0 ≤ v) : (N^2)⁻¹ ≤ boxScaleP0 N v := by
  rw [boxScaleP0,←Real.rpow_add (zero_lt_one.trans_le nn),←Real.rpow_natCast,
    ←Real.rpow_neg (zero_le_one.trans nn)]
  apply Real.rpow_le_rpow_of_exponent_le nn
  push_cast
  linarith

lemma bridge_point (nn : 1 ≤ N) (vp : 0 ≤ v) (hr : 1 ≤ R) (l : -1 ≤ u.1) :
    width N u ≤ 2*(boxScaleP0 N v + bridgeReach u) ∧
      scale N u ≤ 2*(R+4)*bridgeScale N v R u.2 := by
  have np := zero_lt_one.trans_le nn
  have a := floor nn vp
  have b := TreeVolume.reach_nn u
  have s := TreeVolume.reach_pos u
  have sz := TreeVolume.bridgeScale_pos np v R u.2
  have d : 0 < boxScaleP0 N v := boxScaleP0_pos np
  have t : |min u.1 0| ≤ 1 := abs_le.mpr ⟨le_min l (by norm_num),
    (min_le_right ..).trans zero_le_one⟩
  have e : |min u.1 0| * ‖u.2.2‖ ≤ bridgeReach u := by
    rw [bridgeReach,min_eq_right t]
    exact le_max_right ..
  have g : ‖(pre u).2.1‖ ≤ ‖u.2.1‖+|min u.1 0| * ‖u.2.2‖ := by
    simpa only [pre,norm_smul,Real.norm_eq_abs] using norm_sub_le u.2.1 (min u.1 0 • u.2.2)
  have h : (boxScaleP0 N v + ‖u.2.1‖)/(R+4) ≤ bridgeScale N v R u.2 :=
    (le_max_right ..).trans (le_max_right ..)
  rw [div_le_iff₀' (by linarith : 0 < R+4)] at h
  have j : ‖u.2.2‖ ≤ (R+4)*bridgeScale N v R u.2 :=
    (le_max_left ..).trans (le_mul_of_one_le_left sz.le (by linarith))
  have k := mul_le_of_le_one_left (norm_nonneg u.2.2) t
  have f := norm_nonneg u.2.1
  exact ⟨max_le (by linarith) (max_le (by linarith) (by linarith)),
    max_le (max_le (by linarith) (max_le (by linarith) (by linarith))) (by linarith)⟩

lemma bridge_cost (nn : 1 ≤ N) (lg : 1 ≤ Real.log N) (vp : 0 ≤ v) (hr : 1 ≤ R)
    (l : -1 ≤ u.1) (pp : 0 < p) (qp : 0 < Q)
    (lo : p/2 ≤ width N u) (sq : Q/2 ≤ scale N u) :
    bridge N v R a T u ≤ ENNReal.ofReal (256*(R+4)/(p^3*Q)) := by
  have np := zero_lt_one.trans_le nn
  have y := TreeVolume.reach_nn u
  have d := boxScaleP0_pos (d:=v) np
  have s := TreeVolume.bridgeScale_pos np v R u.2
  have g := bridge_point nn vp hr l
  unfold bridge
  split
  · apply ENNReal.ofReal_le_ofReal
    rw [inv_eq_one_div,div_le_div_iff₀ (by positivity [zero_lt_one.trans_le lg]) (by positivity)]
    have r := mul_le_mul (pow_le_pow_left₀ pp.le (by linarith [g.1] :
      p ≤ 4*(boxScaleP0 N v + bridgeReach u)) 3)
      (by linarith [g.2] : Q ≤ 4*(R+4)*bridgeScale N v R u.2) qp.le (by positivity)
    rw [one_mul]
    exact r.trans (by
      have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lg (by linarith :
        0 ≤ 256*(R+4))) (by positivity : 0 ≤ (boxScaleP0 N v + bridgeReach u)^3 *
          bridgeScale N v R u.2)
      linarith only [m])
  exact bot_le

end
end CoulombR12.PinRate
