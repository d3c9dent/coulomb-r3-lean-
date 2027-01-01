import CoulombR12.RepeatPins.Shot

/-! Family of actual physical observations sharing the same projected pin values. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatPins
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
open Reduction
open VelocityTest (name name_ne logOK keptSet)
open Seeds (Compatible graphOf internal)
variable {I₀ J₀ H : Full n} {a₀ : Specification.Route w H}
    {e₁ e₂ : Sym2 (Fin n)}
    (caps : 4*w.α < min A.κ (10*A.a))
    (ep : 0 < η)
open Primitive (full high)
open TreeVolume (Ed label)
variable {u z : Fin n} {C₀ : ℝ} {J : Full n} {l : ℕ} {y₁ r₁ : H.verts}
open TreeVolume hiding tagged
open Measured (times points)
open PinMoment (pin)
open RepeatTree (Test Alone Floor)
open Primitive (Signal Accurate)
open CommonPath (Fits)
open Unforced (grain)
open Comparison (Facts)
open Volume (tagged paired)
variable {j₀ j₁ : Ed a₀.q} {z₁ p₀ : PhasePoint} {o : Bool} {L₁ : Volume.Shell a₀.q}
    {g₁ : Ed a₀.q → RoughPin} {J₁ : Set PhasePoint}
    {x₀ y₀ z₀ : H.verts} {q₀ : RoughPin}
    (r₀ : Measured.Ready F w cal A Λ d M ε D Z v C₀ k b n J₁)
    (dat : Measured.Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L₁ (times g₁) (points g₁ z₁) B hn hc)
    (δ₀ : w.δ' ≤ w.p.deltaStar) (term : Graph.Terminal w D Z n)
    (ok : MixedPins.room w cal A n)
    (low : ∀ j, -A.Tbar ≤ (g₁ j).1)
    (facts : Facts cal w A B) (acc : Accurate full F w A B)
    (ray : Rays.Ready F cal w A Λ M C n)
    (off : Interior.marks a₀ = ∅)

variable (site : Place a₀ x₀ y₀ r₁ z₀ j₀ j₁ l)
    (seen : Test F A hn hc (graphOf a₀) x₀ y₀ r₁)
    (len : a = A.Tbar)
    (vp : v ≤ 1/100)
    (dp : d ≤ 1/100)
    (read : ∀ j ∈ internal a₀, ∃ J, Dates.Reading F.base A w
      (labels hn hc (label a₀.q j)) J d M (g₁ j).1)
    (start₀ : Graph.Start F.base w w.c A.ψ (trial F.extended n) x.val)
    (out : Repeated.Outbound F A B)
    (paid : (1+2*F.base.C0+2)*grain n ≤ VelocityTest.lag n^2)

def difference (a₀ : Specification.Route w H) (j : Ed a₀.q) (z : Fin n) (q : RoughPin) :=
  CommonPath.unshear q.1 (orient a₀ j z q).2

def OnEdge (a₀ : Specification.Route w H) (j : Ed a₀.q) (q : RoughPin)
    (B : GroupSystem n) :=
  pin q.1 ∈ Icc 0 B.t₁ ∧ ∀ i z, label a₀.q j = s(z,i) →
    dist (difference a₀ j z q) (history B (pin q.1) z - history B (pin q.1) i) ≤ 4*grain n

structure Trace (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings)
    (S : Threshold W (Initial.law F.extended)) (C : ℝ)
    (chk : Comparison.Check F S c₀ d₁ D₁ 0 n) (m₁ : ℕ)
    (a₀ : Specification.Route w H) (x y r z : H.verts)
    (j₀ j₁ : Ed a₀.q) (p : PhasePoint) (g : Ed a₀.q → RoughPin) (B : GroupSystem n) : Prop where
  init : dist p (history B 0 x) ≤ grain n
  root : ‖p‖ ≤ spanR F.base w.β + 1
  tested : RepeatHit.Tested F S w A C chk m₁ B x y z
  fits : ∀ i ∈ a₀.J.verts, CommonPath.Fits F w A C B i.val (pulse a₀ j₀ T x r i (g j₀))
  relative : ∀ j ∈ internal a₀, OnEdge a₀ j (g j) B
  permit : Route.Permit (VelocityTest.lag n) (endPin a₀ j₁ y (g j₁))
  late : VelocityTest.lag n ≤ (endPin a₀ j₁ y (g j₁)).1 →
    RepeatHit.Shot B x y z (endPin a₀ j₁ y (g j₁))

include dat off vp low r₀ in
lemma edge (m : j₀ ∈ internal a₀) : OnEdge a₀ j₀ (g₁ j₀) B := by
  have a := VelocityPath.measured dat r₀.regular.reg.bar (VelocityVolume.plain off m)
  refine ⟨a.1,fun i z e => ?_⟩
  have b := (neg_le_neg r₀.regular.reg.bar).trans (low j₀)
  exact CommonPath.unshear_le b (relative dat off vp m e)

variable {chk : Comparison.Check F S c₀ d₁ D₁ 0 n}
    (path : Stopped F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) hn hc x)
    (core : ∀ i, history B 0 i ∈ Initial.inner F S n)
    (bd : Binned.Bound F w A B)
    (repr : Comparison.Represents F (bulkKStar w.β) D₁ m₁)

include path core bd repr site seen acc facts in
lemma tested (chk : Comparison.Check F S c₀ d₁ D₁ 0 n) :
    RepeatHit.Tested F S w A C chk m₁ B x₀ y₀ z₀ := by
  obtain ⟨p,q⟩ := site.strict seen path
  refine ⟨path.first.mem,cold path acc seen (vertex site.right) ?_,core _,fun _ a => VelocityPath.bounded bd hn _ a,
    ⟨_,Comparison.observed chk path repr facts.groups _ q,fun _ h => path.actual _ h⟩,
    ⟨_,Comparison.observed chk path repr facts.groups _ p,fun _ h => path.actual _ h⟩⟩
  exact not_or.mpr ⟨(different site.one).symm,site.diff⟩

end
end CoulombR12.RepeatPins
