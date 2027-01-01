import CoulombR12.CutWindow.Far

/-! Density on the large-position part is bounded under both the bridge and free laws. -/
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

variable {E : Set RoughPin} (vp : 0 ≤ v) (vl : v ≤ 1/18)
    (off : ¬tagged J br j) (out : ¬paired br j)
    (li : PinRate.Light w B A n τ)

include qp li vp off out in
lemma density (sh : Volume.Shell br)
    (h : ∀ u ∈ E, -1 ≤ u.1 ∧ q ≤ ‖(pre u).2.1‖) :
    laws w cal A v sh J j E ≤ ENNReal.ofReal ((n:ℝ)^τ/(q^3*q)) * volume E := by
  unfold laws Volume.law
  rw [Volume.clock,ite_eq_right out,←Measure.volume_eq_prod]
  apply PinDensity.dominated (Volume.tariff_meas ..)
  intro u m
  obtain ⟨l,x⟩ := h u m
  have b : q/2 ≤ width n u := (half_le_self qp.le).trans
    (x.trans ((le_max_left ..).trans (le_max_right ..)))
  have s : q/2 ≤ scale n u := b.trans (le_max_left ..)
  have nn : 1 ≤ (n:ℝ) := by linarith [li.nn]
  have hr := boundsR B w.β
  have pos : 0 ≤ q^3*q := by positivity
  simp only [Volume.tariff,out,off,↓reduceIte,Volume.ordinary]
  split
  · exact (PinRate.bridge_cost (a:=A.Tbar) (T:=B.T) nn li.lg vp hr.1 l qp qp b s).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right li.bridge pos))
  exact (PinRate.free_cost li.nn hr.2 hr.1 B.hT A.tp li.le li.tiny li.fac l qp qp b s).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right li.free pos))

include qp rp rq li vp off out in
lemma far (sh : Volume.Shell br) (lt : T ≤ 1)
    (h : ∀ u ∈ E, Close P U V x y r u ∧ q ≤ ‖(pre u).2.1‖) :
    laws w cal A v sh J j E ≤
      ENNReal.ofReal ((n:ℝ)^τ*(2*unitBallVolumeR3^2)*(r^4/q^2)) := by
  have f := density (cal:=cal) qp vp off out li sh (fun u hu => ⟨(h u hu).1.1,(h u hu).2⟩)
  have a := (measure_mono (μ:=volume) (show E ⊆ tube P U V x y r from
    fun u hu => (h u hu).1)).trans (tube_volume lt)
  refine (f.trans (mul_le_mul_right a _)).trans ?_
  rw [size rp,←ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le rq 2)
    (show 0 ≤ (n:ℝ)^τ * unitBallVolumeR3^2 by positivity)
  field_simp
  linarith only [e]

end
end CoulombR12.CutWindow
