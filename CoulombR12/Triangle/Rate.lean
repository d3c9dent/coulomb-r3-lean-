import CoulombR12.Triangle.Measure

/-! The reference-law triangle cost, including its logarithmic density loss, saves the full launch power. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Triangle
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
open Comparison (monitor Check Represents Grouped region)
open LaunchTest (fine tolerance)
attribute [local irreducible] Density.move
variable {n k m : ℕ} {a T D R C L N c s t r d ℓ κ K α β γ : ℝ}
    {F : FlowData a T} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
    {P : GroupSystem n} {w : Coordinates.Range} {A : Graph.Settings}
    {Λ : Finset ℝ} {D₀ Z : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {H : SimpleGraph (Fin n)} {i j : Fin n}
    {chk : Check F S c d D 0 n}
open ChordData (sharp floorV)
open TreeVolume (here spanR)
open VelocityPath (Smooth errorFee)
open ChordFlight (fee fee₀ Near)
variable {cal : Passages.Angles.Calibration F.base} {b l : ℕ} {χ : ℝ}
    {Q : GroupSystem n} {o : Fin n} {e : RoughPin} {y : PhasePoint}
    {V : ℝ → R3} {X : ℝ → PhasePoint}
open FineGate (Sizes Fit Pass gate clamp delay sweep narrow wide)
open Passages.Angles (Calibration)
open ChordData (Pin Close)
variable {Y : ℝ → PhasePoint} {μ : Measure R3} {U : Set RoughPin}
    (pn : Sizes F w Z α k b l n)

open Jump (Order)
lemma pay_order (F : FlowData a T) (w : Coordinates.Range) (cal : Calibration F.base) (D R : ℝ) :
    Order (-(1.9:ℝ)*Initial.ud) (pay F w cal D R) := by
  have p := Order.coeff (Route.toll a T R) (-(0.00005:ℝ))
  have q := (Order.num (Route.size R)).mul (Order.coeff (width w cal) (-(0.005:ℝ)))
  have v := (Order.coeff (SlowLaunch.price F.toDensity (AnchorPath.cost w cal))
    (-(0.00008:ℝ))).mul (Order.num T)
  have i := (Order.num T).mul (Order.pow (257*unitBallVolumeR3) (-Initial.ud) 2)
  have b := (Order.reciprocal (-Initial.ud)).mul (Order.power Jump.testExp)
  have j := (Order.quotient (Probe.price F.toDensity (wide F w D)) (-(0.499:ℝ))
    (-(0.36:ℝ))).mul (Order.num T)
  refine (((p.add q).add (v.add ((i.add b).add j))).weaken (t:=-(1.9:ℝ)*Initial.ud) ?_).congr ?_
  · norm_num [Initial.ud,Jump.testExp]
  filter_upwards with N
  simp only [pay,charge,ChordData.slow,narrow,sweep,FineGate.delay,Gate.amount,Gate.splitCost,
    Real.volume_Icc,sub_zero,Route.gain]

lemma log_order (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings) :
    Order Jump.logExp (RepeatMeasure.logFactor F w A) := by
  have cp : 0 ≤ Volume.constant w F.base A := zero_le_one.trans (le_max_left ..)
  refine (Order.logarithms _ 3 cp).congr ?_
  filter_upwards with N
  simp [Route.major,RepeatMeasure.logFactor]

def Affordable (F : FlowData a T) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (D : ℝ) (n : ℕ) :=
  RepeatMeasure.logFactor F w A n * pay F w cal D (Volume.extent w F.base) n ≤
    ENNReal.ofReal ((n:ℝ)^(-Initial.ud))

theorem affordable (F : FlowData a T) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (D : ℝ) : ∀ᶠ n : ℕ in atTop, Affordable F w cal A D n :=
  tendsto_natCast_atTop_atTop.eventually
    (((log_order F w A).mul (pay_order F w cal D (Volume.extent w F.base))).absorb
      (by norm_num [Jump.logExp,Initial.ud] : _ < -Initial.ud))

end
end CoulombR12.Triangle
