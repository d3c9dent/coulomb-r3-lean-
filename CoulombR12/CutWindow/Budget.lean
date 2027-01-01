import CoulombR12.CutWindow.Large

/-! All constants and logarithmic factors in the one-pin estimate are subpower. -/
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

def ordinary (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) (n : ℕ) :=
  Volume.constant w B A * Real.log n ^ 3

structure Budget (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings)
    (n : ℕ) (τ : ℝ) : Prop where
  li : PinRate.Light w F.base A n τ
  fees : Volume.OrdinaryFees w F.base A n
  near : ∃ C, Packing F.toDensity C ∧
    ordinary w F.base A n * (8*C*unitBallVolumeR3) ≤ (n:ℝ)^τ
  far : 2*unitBallVolumeR3^2 ≤ (n:ℝ)^τ
  add : 64 ≤ (n:ℝ)^τ
  slow : ordinary w F.base A n * (F.base.T - -A.Tbar) *
    (257*unitBallVolumeR3*2^2) ≤ (n:ℝ)^τ

lemma budget (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings) (tp : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, Budget F w A n τ := by
  obtain ⟨C,h⟩ := pack F.toDensity
  have a : 0 ≤ Volume.constant w F.base A := zero_le_one.trans (le_max_left ..)
  have c : 0 ≤ F.base.T - -A.Tbar := by linarith [F.base.hT,A.tp]
  have l := zero_le_one.trans h.1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (PinRate.light w F.base A tp),
    Volume.ordinary_fees w F.base A,
    tendsto_natCast_atTop_atTop.eventually (PinMoment.log_budget tp
      (show 0 ≤ Volume.constant w F.base A*(8*C*unitBallVolumeR3) by
        positivity [unitBallVolumeR3_nonneg]) 3),
    Returns.Subpower.const (2*unitBallVolumeR3^2) τ tp,Returns.Subpower.const 64 τ tp,
    tendsto_natCast_atTop_atTop.eventually (PinMoment.log_budget tp
      (show 0 ≤ Volume.constant w F.base A * (F.base.T - -A.Tbar) *
        (257*unitBallVolumeR3*2^2) by positivity [unitBallVolumeR3_nonneg]) 3)]
      with n g f b d e y
  simp only [Real.rpow_zero,mul_one] at b y
  refine ⟨g,f,⟨C,h,?_⟩,d,e,?_⟩
  · unfold ordinary
    exact le_trans (by apply le_of_eq;ring) b
  unfold ordinary
  exact le_trans (by apply le_of_eq;ring) y

end
end CoulombR12.CutWindow
