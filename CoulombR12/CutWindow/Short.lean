import CoulombR12.CutWindow.Velocity

/-! A fixed short lag controls oscillation by the speed scale, allowing small impulses. -/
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

def step (P : Density T) := 1/(16*(1+P.M*growth P))

lemma step_pos (P : Density T) : 0 < step P := by
  unfold step
  positivity [P.m_nonneg,growth_pos P]

variable (short : |t-s| ≤ step P)
    (impulse : (U.cost+V.cost)*growth P ≤ q/8)

include short st tt in
lemma free (a : ‖x-y‖ ≤ 2*b) :
    ‖((P.move s t x).2-(P.move s t y).2) - (x.2-y.2)‖ ≤ b/8 := by
  have e := difference (P:=P) st tt x y
  have d := P.m_nonneg
  have g := growth_pos P
  have h : 0 ≤ b := by linarith [norm_nonneg (x-y)]
  have u : P.M*growth P*|t-s| ≤ 1/16 := by
    unfold step at short
    rw [le_div_iff₀ (by positivity)] at short
    linarith only [short,abs_nonneg (t-s)]
  refine e.trans ?_
  linarith only [mul_le_mul_of_nonneg_right u (norm_nonneg (x-y)),a]

include short st tt impulse in
lemma forced (a : ‖x-y‖ ≤ 2*b) (h : q ≤ b) :
    ‖((U.go P s t x).2-(V.go P s t y).2) - (x.2-y.2)‖ ≤ b/4 := by
  have c := free (P:=P) st tt short a
  have f := coast (P:=P) st tt U x
  have g := coast (P:=P) st tt V y
  have k := norm_sub_le _ _ |>.trans (add_le_add f g)
  rw [sub_sub_sub_comm] at k
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((P.move s t x).2-(P.move s t y).2) _).trans ?_
  linarith only [c,k,h,impulse]

end
end CoulombR12.CutWindow
