import CoulombR12.OtherBudget.Retained

/-! Relative velocity over a short interval from arbitrary prescribed flights. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutWindow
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
open Returns (Force growth growth_one growth_pos)
open scoped Interval
open PinMoment (pin)
attribute [local irreducible] Force.go
variable {P : Density T} {s t r b : ℝ} {x y : PhasePoint}
    {V : Force T} {ve : R3} {D : ℝ}
    (st : s ∈ Icc 0 T) (tt : t ∈ Icc 0 T)
    (qp : 0 < q) (rp : 0 < r) (rq : r ≤ q)

include st tt in
lemma difference (x y : PhasePoint) :
    ‖((P.move s t x).2-(P.move s t y).2) - (x.2-y.2)‖ ≤
      P.M*(growth P*‖x-y‖)*|t-s| := by
  let f (x : PhasePoint) (u : ℝ) := selfField P.f u (P.move s u x).1
  have c (x : PhasePoint) : IntervalIntegrable (f x) volume s t :=
    (((P.rhs_cont s x).snd.integrableOn_Icc (μ:=volume)).mono_set
      (uIcc_subset_Icc st tt)).intervalIntegrable
  have h (x : PhasePoint) : (P.move s t x).2-x.2 = ∫ u in s..t, f x u := by
    have e := P.vel_step st st tt x
    rw [P.move_self st] at e
    exact e
  rw [sub_sub_sub_comm,h,h,←intervalIntegral.integral_sub (c x) (c y)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  have m := uIcc_subset_Icc st tt (uIoc_subset_uIcc hu)
  have a := (0 : Force T).dist_go P st m x y
  simp only [Force.zero_go,dist_eq_norm] at a
  exact (Window.spatial_lip P m _ _).trans (mul_le_mul_of_nonneg_left
    ((norm_fst_le _).trans a) P.m_nonneg)

include st tt in
lemma coast (U : Force T) (x : PhasePoint) :
    ‖(U.go P s t x).2-(P.move s t x).2‖ ≤ U.cost*growth P := by
  have b := U.stability P st tt x
  rw [dist_eq_norm] at b
  exact (norm_snd_le _).trans b

end
end CoulombR12.CutWindow
