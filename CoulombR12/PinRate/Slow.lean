import CoulombR12.PinRate.Integral
import CoulombR12.IntervalVolume.Narrow

/-! For relative velocity below the comparison radius, the two-dimensional gain comes from the velocity integral alone. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PinRate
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

open Returns.Chart (multiplier multiplier_pos)
open RelativeDate (Seen)
open OrdinaryCost (nearby)
open Returns (growth)
variable {cal₀ : Calibration F.base}
    (li : Light w F.base A n τ) (vp : 0 ≤ v)
    (off : ¬tagged J br j) (out : ¬paired br j)
    (ready : RelativeDate.Ready F S d (RelativeDate.factor F.toDensity) (2*R) (growth F.toDensity) τ n)
    (counted₁ : count n τ) (cap : R ≤ (n:ℝ))
    (cost : U.cost ≤ 1) (floorq : (n:ℝ)^(-(1:ℝ)) ≤ q)
    (hi : ∀ y ∈ Y, scale n y.2 ≤ R ∧ q ≤ scale n y.2 ∧
      Seen F.toDensity U o (nearby F S τ n) d q n y)

open Spread (Mild)

def band (R q : ℝ) : Set Sample :=
  closedBall (0:PhasePoint) R ×ˢ {y : RoughPin | ‖y.2.2‖ ≤ q}

def fee (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) (R : ℝ) (n : ℕ) :=
  Interior.size R * VelocityVolume.charge A.Tbar B.T
    (Volume.constant w B A * Real.log n ^ 3) 2

lemma mild (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) (R : ℝ) :
    Mild (fee w B A R) :=
  (Mild.const (show Interior.size R ≠ ⊤ from (measure_closedBall_lt_top ..).ne)).mul
    (((IntervalVolume.log_mild w B A).mul (Mild.real _)).mul (Mild.real _))

include vp off out in
lemma slow (h : Volume.OrdinaryFees w B A n) (vl : v ≤ 1/18)
    (sh : Volume.Shell br) (qp : 0 < q) (R : ℝ) :
    (volume.prod (laws w cal A v sh J j)) (band R q) ≤ fee w B A R n * ENNReal.ofReal (q^2) := by
  let E := {y : RoughPin | ‖y.2.2‖ ≤ q}
  have eu : MeasurableSet E := measurableSet_le measurable_snd.snd.norm measurable_const
  let f := E.indicator (fun _ => (1:ℝ≥0∞))
  have a (p : RoughPin) (m : f p ≠ 0) : ‖p.2.2‖ ≤ q :=
    by_contra fun g => m (indicator_of_notMem g _)
  have u := VelocityVolume.slice (mul_pos two_pos qp) (Volume.extent_pos ..)
    (h.control br vp vl j) (measurable_const.indicator eu)
    (fun x => show f x ≤ 1 by unfold f; by_cases l : x ∈ E <;> simp [l])
    (fun x y ax ay _ => by
      rw [dist_eq_norm,two_mul]
      exact (norm_sub_le ..).trans (add_le_add (a x ax) (a y ay)))
  rw [lintegral_indicator_const eu,one_mul,one_mul] at u
  rw [band,Measure.prod_prod,Volume.price_eq _ _ _ _ _ _ _ out,ite_eq_right off,one_smul]
  refine (mul_le_mul_right u _).trans_eq ?_
  rw [fee,VelocityVolume.charge,VelocityVolume.charge,mul_pow,←mul_assoc (257*unitBallVolumeR3),
    ENNReal.ofReal_mul (by positivity [unitBallVolumeR3_nonneg] :
      0 ≤ 257*unitBallVolumeR3*(2:ℝ)^2)]
  simp only [Interior.size,mul_assoc]

end
end CoulombR12.PinRate
