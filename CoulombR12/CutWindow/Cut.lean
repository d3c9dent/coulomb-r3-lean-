import CoulombR12.CutWindow.Lanes

/-! Uniform concentration bound at a cut edge, for both the unforced and prescribed-force cases. -/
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
variable {cal₀ : Calibration F.base} (bd : Budget F w A n τ)
    (tiny : (U.cost+V.cost)*growth F.toDensity ≤ q/8)
    (hit : ∀ u ∈ E, Close F.toDensity U V x y r u)
    (sep : ∀ u ∈ E, q ≤ ‖(pre u).2‖)

include qp rp bd vp vl off out tiny hit sep in
theorem cut (sh : Volume.Shell br) :
    laws w cal₀ A v sh J j E ≤ ENNReal.ofReal ((n:ℝ)^(3*τ)*(r^4/q^2)) := by
  rcases le_total (8*r) q with h|h
  · exact high qp rp vp vl off out bd tiny hit sep sh h
  refine (any_scale rp vp vl off out bd hit sh).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_comm (3:ℝ) τ,Real.rpow_mul (Nat.cast_nonneg n),Real.rpow_ofNat]
  have s := bd.add
  have v : 0 < (n:ℝ)^τ := by linarith
  have w : q ≤ (n:ℝ)^τ * r := h.trans (mul_le_mul_of_nonneg_right (by linarith) rp.le)
  have e := pow_le_pow_left₀ qp.le w 2
  rw [mul_pow] at e
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (n:ℝ)^τ*r^2)).trans_eq (by ring)

include bd vp vl off out rp in
lemma velocity (sh : Volume.Shell br) (h : ∀ u ∈ E, ‖u.2.2‖ ≤ r) :
    laws w cal₀ A v sh J j E ≤ ENNReal.ofReal ((n:ℝ)^τ * r^2) := by
  refine (measure_mono (show E ⊆ {u : RoughPin | ‖u.2.2‖ ≤ r} from fun _ a => h _ a)).trans
    (ball rp vp vl off out bd sh (measurableSet_le measurable_snd.snd.norm measurable_const) ?_)
  intro u a t b _
  rw [dist_eq_norm,two_mul]
  exact (norm_sub_le ..).trans (add_le_add a b)

end
end CoulombR12.CutWindow
