import CoulombR12.SeparatedLaunch.Recorded

/-! The entire singular small-velocity contribution scales like the square of the velocity radius. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SeparatedLaunch
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}
open LaunchPrice (gap fine cut pay)
open PairIntegral (Pair cost raw raw_m edge active upper keep Borel kept_m Paid)
open FreeLaunch (Rules Target admitted record)
open FreeDwell (cap factor duration tube slab)
open LaunchTest (tolerance)

variable (F : FlowData a T) (i : Bin n C)

def small (x z : PhasePoint) (r : ℝ) (k : PhasePoint × ℝ) :=
  tube (coast F k.2 x).1 (coast F k.2 z).2 (C*i.p) r (coast F k.2 k.1)

lemma small_m (x z : PhasePoint) (r : ℝ) :
    Measurable (small F i x z r) := by
  have a : Measurable fun k : PhasePoint × ℝ => coast F k.2 x :=
    (FreeDwell.coast_m F).comp (measurable_snd.prodMk measurable_const)
  have b : Measurable fun k : PhasePoint × ℝ => coast F k.2 k.1 :=
    (FreeDwell.coast_m F).comp (measurable_snd.prodMk measurable_fst)
  have c : Measurable fun k : PhasePoint × ℝ => coast F k.2 z :=
    (FreeDwell.coast_m F).comp (measurable_snd.prodMk measurable_const)
  have d : Measurable fun k : PhasePoint × ℝ =>
      slab (coast F k.2 x).1 (C*i.p) (coast F k.2 k.1).1 :=
    Measurable.ite (measurableSet_le (b.fst.dist a.fst) measurable_const) measurable_const measurable_const
  exact d.mul ((FreeDwell.cap_m r).comp (b.snd.sub c.snd))

lemma small_price (x z : PhasePoint) (cn : 0 ≤ C) (rp : 0 ≤ r) :
    (∫⁻ k, small F i x z r k ∂(volume.prod (volume.restrict (Icc (-a) T)))) ≤
      ENNReal.ofReal (unitBallVolumeR3*(C*i.p)^3 * (2*Real.pi*r^2) * 2) := by
  have h := small_m F i x z r
  have t := i.pp
  have l := TwoChords.unitBallVolumeR3_pos
  rw [lintegral_prod _ h.aemeasurable,
    lintegral_lintegral_swap (f:=fun y s => small F i x z r (y,s)) h.aemeasurable]
  have u (s : ℝ) (hs : s ∈ Icc (-a) T) :
      (∫⁻ y, small F i x z r (y,s)) ≤
        ENNReal.ofReal (unitBallVolumeR3*(C*i.p)^3 * (2*Real.pi*r^2)) :=
    (FreeDwell.tube_price hs (show 0 ≤ C*i.p by positivity) rp
      (coast F s x).1 (coast F s z).2).le
  refine (setLIntegral_mono measurable_const u).trans ?_
  rw [setLIntegral_const,Real.volume_Icc,←ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (show T- -a ≤ 2 by linarith [F.haT,F.hT]) (by positivity))

lemma majorant (rp : 0 < r) (R : ℝ) (w : R3) :
    cap R w ≤ cap r w + ENNReal.ofReal r⁻¹ := by
  refine (indicator_le_self (closedBall (0:R3) R)
    (fun v : R3 => (ENNReal.ofReal ‖v‖)⁻¹) w).trans ?_
  rcases le_total ‖w‖ r with h|h
  · rw [cap,indicator_of_mem (mem_closedBall_zero_iff.mpr h)]
    exact le_add_right le_rfl
  rw [ENNReal.ofReal_inv_of_pos rp]
  exact le_add_left (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal h))

end
end CoulombR12.SeparatedLaunch
