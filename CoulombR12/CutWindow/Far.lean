import CoulombR12.CutWindow.Price

/-! The six-dimensional volume of a comparison tube is unchanged by undoing the shear. -/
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

def tube (P : Density T) (U V : Force T) (x y : PhasePoint) (r : ℝ) :=
  {u | Close P U V x y r u}

lemma tube_meas : MeasurableSet (tube P U V x y r) := by
  have a (W : Force T) (z : PhasePoint) :
      Continuous fun u : RoughPin => W.go P 0 (pin u.1) z :=
    W.continuous_go _ continuous_const (continuous_fst.max continuous_const) continuous_const
  have h : Continuous fun u : RoughPin => gap P U V x y (pin u.1) := (a U x).sub (a V y)
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (TreeVolume.pre_cont.snd.dist h).measurable measurable_const))

lemma tube_volume (lt : T ≤ 1) :
    volume (tube P U V x y r) ≤ ENNReal.ofReal 2 * Interior.size r := by
  rw [Measure.volume_eq_prod,Measure.prod_apply tube_meas,mul_comm]
  refine (lintegral_mono (g:=(Icc (-1:ℝ) 1).indicator (fun _ => Interior.size r)) ?_).trans_eq ?_
  · intro t
    let E := Prod.mk t ⁻¹' tube P U V x y r
    by_cases e : t ∈ Icc (-1:ℝ) 1
    · have me : MeasurableSet E := tube_meas.preimage (measurable_const.prodMk measurable_id)
      rw [indicator_of_mem e]
      change volume E ≤ _
      rw [←(TreeVolume.cast_preserves t).measure_preimage me.nullMeasurableSet]
      refine le_trans (measure_mono ?_) (Interior.size_center (gap P U V x y (pin t)) r).le
      intro z h
      have c : dist (pre (t,Restoration.castPin t z)).2 (gap P U V x y (pin t)) ≤ r := h.2.2
      rw [TreeVolume.pre_cast] at c
      exact mem_closedBall.mpr c
    rw [indicator_of_notMem e]
    have b : E = ∅ :=
      eq_empty_of_forall_notMem fun _ h => e ⟨h.1,h.2.1.trans lt⟩
    exact (congrArg volume b).trans_le (measure_empty.le)
  rw [lintegral_indicator_const measurableSet_Icc,Real.volume_Icc]
  norm_num

include rp in
lemma size : Interior.size r = ENNReal.ofReal (unitBallVolumeR3^2*r^6) := by
  rw [Interior.size,show (0:PhasePoint) = ((0:R3),(0:R3)) from rfl,
    ←closedBall_prod_same,Measure.volume_eq_prod R3 R3,Measure.prod_prod,
    TreeVolume.ball_vol _ rp.le,←ENNReal.ofReal_mul (by positivity [unitBallVolumeR3_nonneg])]
  congr 1
  ring

end
end CoulombR12.CutWindow
