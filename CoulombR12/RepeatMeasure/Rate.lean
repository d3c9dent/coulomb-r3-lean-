import CoulombR12.RepeatMeasure.Fee

/-! The time and velocity costs, including the pin density and the initial collar, save N to the power minus ud. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatMeasure
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

open Primitive (full price Signal Accurate)
open Unforced (grain)
open TreeVolume (Ed)
open TreeVolume.Kick (shear_gap cast_sub)
open PinMoment (pin)
open Restoration (castPin segment)
open Seeds (internal)
variable {H : Full n} {a₀ : Specification.Route w H}
    {p₀ : PhasePoint} {g : ℝ → R3} {l : ℕ} {U : Set (GroupSystem n)}
open CommonPath (Tracks Fits step factor limit)
open Comparison (error)
open TreeVolume (here)
variable {X₁ X₂ : ℝ → PhasePoint} {b₀ : RoughPin} {o : Fin n}
    {c : ℝ} {γ : H.verts} {R : ℝ}
open RepeatHit (Shot Tested hit Size)
open Probe
variable {m₀ : Measure R3} [IsProbabilityMeasure m₀] {E : Set Launch}
    {ν : Measure RoughPin} {K₀ : ℝ≥0∞} {S₁ : Set RoughPin}
    {r₁ : Comparison.Check F S c₀ d₁ D₁ 0 n} {N : ℝ}

open Jump (Order)
def logFactor (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings) (N : ℝ) :=
  ENNReal.ofReal (Volume.constant w F.base A * Real.log N ^ 3)

def price (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings) (C N : ℝ) :=
  logFactor F w A N * pay F.toDensity A.Tbar (Volume.extent w F.base) (limit F w C) N

lemma pay_order (P : Density T) (a R D : ℝ) :
    Order (-(1.9:ℝ)*Initial.ud) (pay P a R D) := by
  have p := Order.coeff (Route.toll a T R) (-(3/100:ℝ))
  have q := (Order.power (-(3/100:ℝ))).mul (Order.num (Route.size R))
  have i := (Order.num T).mul (Order.pow (257*unitBallVolumeR3) (-Initial.ud) 2)
  have b := (Order.reciprocal (-Initial.ud)).mul (Order.power Jump.testExp)
  have j := (Order.quotient (Probe.price P D) (-(1/20:ℝ)) (-(3/100:ℝ))).mul (Order.num T)
  refine (((p.add q).add ((i.add b).add j)).weaken (t:=-(1.9:ℝ)*Initial.ud) ?_).congr ?_
  · norm_num [Initial.ud,Jump.testExp]
  filter_upwards with N
  simp only [pay,fee,VelocityTest.lag,RepeatHit.hit,Gate.amount,Gate.splitCost,Real.volume_Icc,sub_zero,Route.gain]

def ReadyFee (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings)
    (C : ℝ) (n : ℕ) :=
  2 * price F w A C n * VelocityVolume.area F w ≤ ENNReal.ofReal ((n:ℝ)^(-Initial.ud))

theorem readyFee (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ReadyFee F w A C n := by
  have cp : 0 ≤ Volume.constant w F.base A := zero_le_one.trans (le_max_left ..)
  have c : Order Jump.logExp (logFactor F w A) := by
    refine (Order.logarithms _ 3 cp).congr ?_
    filter_upwards with N
    simp [Route.major,logFactor]
  have e := Order.const (VelocityVolume.area F w) (by
    unfold VelocityVolume.area Interior.size;exact measure_closedBall_lt_top.ne)
  exact tendsto_natCast_atTop_atTop.eventually
    ((((Order.const 2 (by norm_num)).mul (c.mul (pay_order F.toDensity A.Tbar
      (Volume.extent w F.base) (limit F w C)))).mul e).absorb
        (by norm_num [Jump.logExp,Initial.ud] : _ < -Initial.ud))

end
end CoulombR12.RepeatMeasure
