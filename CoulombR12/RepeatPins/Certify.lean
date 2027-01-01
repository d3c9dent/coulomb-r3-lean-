import CoulombR12.RepeatPins.Trace

/-! A physical witness supplies all the estimates for the common launch test. -/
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

variable {chk : Comparison.Check F S c₀ d₁ D₁ 0 n}
    (path : Stopped F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) hn hc x)
    (core : ∀ i, history B 0 i ∈ Initial.inner F S n)
    (bd : Binned.Bound F w A B)
    (repr : Comparison.Represents F (bulkKStar w.β) D₁ m₁)


include path core bd repr site seen acc facts dat off vp low r₀ δ₀ term ok ray len read dp start₀ out paid

theorem certify {g : Ed a₀.q → RoughPin} (agree : ∀ j ∈ internal a₀, g₁ j = g j)
    (initial : p₀ ∈ closedBall (history B 0 x₀) (boxScaleP0 n v)) :
    Trace F w A S C chk m₁ a₀ x₀ y₀ r₁ z₀ j₀ j₁ p₀ g B := by
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have u := (mem_closedBall.mp initial).trans (fine nn vp)
  refine ⟨u,?_,tested facts acc site seen path core bd repr chk,?_,?_,?_,?_⟩
  · have z := VelocityPath.bounded bd hn x₀ (left_mem_Icc.mpr path.pos.le)
    rw [dist_eq_norm] at u
    have k : grain n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos nn
      (neg_nonpos.mpr full.pos.le)
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add u z).trans (by linarith))
  · intro i m
    rw [←agree j₀ site.held]
    exact fixed path r₀ dat δ₀ term ok low facts acc ray seen site.spec (different site.two) (vertex m)
  · intro j m
    rw [←agree j m]
    exact edge r₀ dat low off vp m
  · rw [←agree j₁ site.last.1]
    exact permit path dat off site seen len vp dp read start₀ paid
  rw [←agree j₁ site.last.1]
  exact shot path dat off site seen len vp dp read out

end
end CoulombR12.RepeatPins
