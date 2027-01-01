import CoulombR12.CutWindow.Budget

/-! A velocity-only bound applies without a phase separation assumption. -/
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

include rp bd vp vl off out in
lemma ball (sh : Volume.Shell br) (m : MeasurableSet E)
    (h : ∀ u ∈ E, ∀ t ∈ E, u.1 = t.1 → dist u.2.2 t.2.2 ≤ 2*r) :
    laws w cal₀ A v sh J j E ≤ ENNReal.ofReal ((n:ℝ)^τ * r^2) := by
  let f := E.indicator (fun _ => (1:ℝ≥0∞))
  have a (u : RoughPin) (hu : f u ≠ 0) : u ∈ E := by
    by_contra g
    exact hu (indicator_of_notMem g _)
  have z := VelocityVolume.slice (mul_pos two_pos rp) (Volume.extent_pos ..)
    (bd.fees.control br vp vl j) (measurable_const.indicator m)
    (fun u => show f u ≤ 1 by unfold f;by_cases l : u ∈ E <;> simp [l])
    (fun u t e b => h u (a u e) t (a t b))
  rw [lintegral_indicator_const m,one_mul,one_mul] at z
  rw [Volume.price_eq _ _ _ _ _ _ _ out,ite_eq_right off,one_smul]
  refine z.trans ?_
  have l := Real.log_nonneg (by linarith [bd.li.nn] : 1 ≤ (n:ℝ))
  have c : 0 ≤ Volume.constant w F.base A := zero_le_one.trans (le_max_left ..)
  have d : 0 ≤ F.base.T - -A.Tbar := by linarith [F.base.hT,A.tp]
  rw [VelocityVolume.charge,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((le_of_eq (by unfold ordinary;ring)).trans
    (mul_le_mul_of_nonneg_right bd.slow (sq_nonneg r)))

include rp bd vp vl off out hit in
lemma any_scale (sh : Volume.Shell br) :
    laws w cal₀ A v sh J j E ≤ ENNReal.ofReal ((n:ℝ)^τ * r^2) := by
  refine (measure_mono (show E ⊆ tube F.toDensity U V x y r from fun _ e => hit _ e)).trans
    (ball rp vp vl off out bd sh tube_meas ?_)
  intro u a t b time
  have d := (dist_triangle_right (pre u).2 (pre t).2
    (gap F.toDensity U V x y (pin t.1))).trans (add_le_add
      (by rw [←time];exact a.2.2 : dist _ _ ≤ r) b.2.2)
  rw [dist_eq_norm] at d ⊢
  exact (norm_snd_le _).trans (d.trans_eq (two_mul r).symm)

end
end CoulombR12.CutWindow
