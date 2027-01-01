import CoulombR12.Fan.Middle
import CoulombR12.Launch.Marks
import CoulombR12.Initial.Forecast

/-! Cost of registration in the launch variables under the original iid density. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

theorem density_outer (B : IntervalBackground) (g : volume U ≠ ⊤) :
    (Initial.law B).real U ≤ B.Cf * volume.real U := by
  have h := Local.finite_density (B.hf_bound 0 ⟨le_rfl,B.hT.le⟩)
  have i : Initial.law B U ≤ ENNReal.ofReal B.Cf * volume U := h U
  have l := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top g) i
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal B.hCf.le] at l
  exact l

def remoteCoeff (B : IntervalBackground) (R : ℝ) :=
  B.Cf * (2*swept R)^3 * unitBallVolumeR3

theorem remote_nn (B : IntervalBackground) (rn : 0 ≤ R) : 0 ≤ remoteCoeff B R := by
  unfold remoteCoeff swept
  positivity [B.hCf,IntervalBackground.unitBallVolumeR3_pos]

theorem record (P : Density T) (B : IntervalBackground) (rn : 0 ≤ R) (pp : 0 < p)
    (wx : LaunchTest.Range K L) (goodZ : Z₀ ∈ good P D q m)
    (passes : LaunchTest.test P K L d D m q X₀ s ≤ A)
    (step : ∀ y ∈ U, ∃ I : Set ℝ, p ≤ volume.real I ∧
      ∀ a ∈ I, dist (P.move 0 a y).1 (X₀ a) ≤ 2*(swept R*p) ∧
      (a,(P.move 0 a y).2) ∈ LaunchTest.event P K d q s X₀ Z₀) :
    (Initial.law B).real U ≤ remoteCoeff B R * p^2 * A := by
  let E := LaunchTest.event P K d q s X₀ Z₀
  let r := swept R*p
  have rp : 0 < r := by unfold r swept; positivity
  have v := LaunchTest.reg_volume P wx d q s X₀ Z₀
  have w := LaunchTest.event_meas P wx.closed d q s X₀ Z₀
  obtain ⟨j,f,h⟩ := LaunchTest.registered P X₀ rp w (v.trans_ne ENNReal.ofReal_ne_top)
  have i : ∀ y ∈ U, p ≤ fibre volume (LaunchTest.register P X₀ r E) y := by
    intro y hy
    obtain ⟨I,l,o⟩ := step y hy
    have b : Prod.mk y ⁻¹' LaunchTest.register P X₀ r E ⊆ Icc 0 T :=
      fun _ g => g.2.1
    refine l.trans (measureReal_mono ?_ (ne_top_of_le_ne_top
      isCompact_Icc.measure_lt_top.ne (measure_mono b)))
    intro a ha
    exact ⟨mem_closedBall_zero_iff.mpr (by change ‖(P.move 0 a y).1 - X₀ a‖ ≤ 2*r; rw [←dist_eq_norm]; exact (o a ha).1),(o a ha).2⟩
  obtain ⟨u,c⟩ := occupancy_cost (ν:=volume) (ν₀:=volume) j f pp i
  change p * volume.real U ≤ volume.real (LaunchTest.register P X₀ r E) at c
  rw [h,measureReal_def,measureReal_def,v,ENNReal.toReal_ofReal
    (show 0 ≤ LaunchTest.reg P K L d q s X₀ Z₀ from measureReal_nonneg)] at c
  have l := c.trans (mul_le_mul_of_nonneg_left ((LaunchTest.reg_le goodZ).trans passes)
    (by positivity [IntervalBackground.unitBallVolumeR3_pos]))
  refine (density_outer B u).trans ?_
  apply le_of_mul_le_mul_left _ pp
  rw [←mul_assoc,mul_comm p, mul_assoc]
  refine (mul_le_mul_of_nonneg_left l B.hCf.le).trans_eq ?_
  unfold remoteCoeff r
  ring

end
end CoulombR12.Fan
