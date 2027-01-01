import CoulombR12.Returns.Selected
import CoulombR12.PairCycles.Empty

/-! Scale requirements and the common eventual bounds used by all pair tests. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairCost
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z₅ : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Returns (Weights Threshold returnCondition)
open Comparison (monitor)
open CoulombR12.Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}

open CoulombR12.Tree (μ₀ μ₁)
open Monitor (α₀)
open PairStage (debt)
open ChordSection (Info)
open ChordReturn (scales)
open Passages (cell cell_spec)
variable {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}
    {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    (par : Integrals.Parameters F S w A c d₁ D₁ m M₀ G₂)
    (inp : Seeds.Inputs F w cal A Λ d ε D Z β v η k b)
    (hw : Returns.Admissible W F.toDensity)
    (safe : ∀ᶠ n in atTop, Measured.safe F n (J₅ n))
    (ranked : Ranks.Enough r) (cheap : Seeds.affordable w v) (slack : ε < 9*θ)
    (dp : 0 < D) (fine : Initial.fineMark A.ψ)
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (info₀ : Info obs cal d M ε v η μ₀ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (price : FullMark.Prices F w cal A M 2 v τ n (J₁ ∩ Initial.inner F S n))
    (box : AnchorMeasure.ReadyBox F w Z k (b+1) n μ₁)
    (growth : Seeds.Growth w D Z β η k n)

structure Terms (w : Coordinates.Range) (A : Graph.Settings) (Λ : Finset ℝ)
    (θ v η τ d : ℝ) : Prop where
  cycle : CyclePair.Margin w A θ v τ
  tree : PeakTree.Terms w A θ η τ
  marked : MarkedCost.Terms w A Λ θ v η τ
  fee : MarkCost.Margin w A v θ τ (debt w A) μ₁
  tp : 0 < θ
  vp : 0 < v
  small : 3*v ≤ μ₁/32
  force : w.γ < τ
  step : d ≤ τ

structure Bounds (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (w : Coordinates.Range) (cal : Calibration F.base) (A : Graph.Settings)
    (M τ v : ℝ) (N n : ℕ) : Prop where
  core : PeakTree.Core F S w cal A M τ n
  marked : MarkedCost.Bounds F S w cal A M τ n
  fee : LowTree.Payment F w cal τ n
  middle : MidTree.Conditions F S w cal A M τ n
  cash : DoubleVisit.Cheap F n τ v
  rates : PinRate.Budget F S w A (cell σ F.base.L0/2) (DoubleVisit.cap F w) τ n
  grow : RootLaw.Budget F N n τ
  small : OtherLarge.Small F.base w A τ n
  slow : OtherBudget.Slow w cal A n
  cut : ∃ D₀, CutTest.Budget F S w A n N D₀ τ
  cap : 2*(CoreEstimate.range F.base w.β * cal.Cq) ≤ (n:ℝ)^τ
  corner : CutCorner.Fee F w N n
  lone : LoneTree.Small F.base w A τ n
  trSl : SlowTree.Slow w cal A n
  lag : 2*FineGate.delay n ≤ cell σ F.base.L0

end
end CoulombR12.PairCost
