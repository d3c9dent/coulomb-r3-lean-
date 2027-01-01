import CoulombR12.CutWindow.Short

/-! Linear relative displacement controls the time span of a velocity slice. -/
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

variable (short : |t-s| ≤ step P)
    (impulse : (U.cost+V.cost)*growth P ≤ q/8)

def gap (P : Density T) (U V : Force T) (x y : PhasePoint) (t : ℝ) :=
  U.go P 0 t x - V.go P 0 t y

include short st tt impulse in
lemma linear (a : ‖gap P U V x y s‖ ≤ 2*b) (h : q ≤ b) :
    ‖((gap P U V x y t).1-(gap P U V x y s).1) -
      (t-s) • (gap P U V x y s).2‖ ≤ b/4*|t-s| := by
  let f (u : ℝ) := U.go P 0 u x
  let g (u : ℝ) := V.go P 0 u y
  have cf : Continuous f := U.continuous_go P continuous_const continuous_id continuous_const
  have cg : Continuous g := V.continuous_go P continuous_const continuous_id continuous_const
  have i : Continuous fun u => (f u).2-(g u).2 := cf.snd.sub cg.snd
  have z := left_mem_Icc.mpr (st.1.trans st.2)
  unfold gap
  simp only [Prod.fst_sub,Prod.snd_sub]
  rw [sub_sub_sub_comm,U.pos_step P z st tt,V.pos_step P z st tt,
    ←intervalIntegral.integral_sub (cf.snd.intervalIntegrable _ _) (cg.snd.intervalIntegrable _ _),
    ←intervalIntegral.integral_const,←intervalIntegral.integral_sub
      (i.intervalIntegrable _ _) intervalIntegrable_const]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  have m := uIcc_subset_Icc st tt (uIoc_subset_uIcc hu)
  unfold gap at a
  have e := forced st m ((Local.length_le (uIoc_subset_uIcc hu)).trans short) impulse a h
  rw [U.go_comp P z st m,V.go_comp P z st m] at e
  exact e

end
end CoulombR12.CutWindow
