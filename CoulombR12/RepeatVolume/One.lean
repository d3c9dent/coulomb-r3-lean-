import CoulombR12.RepeatVolume.Measure

/-! Integrating the launch section with the original root volume still imposed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Coordinates.Replay
open PinMoment (edge common pin)
open Passages.Angles (Calibration)
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out Orientation Away Related Fits
  datum truth cell_near buffer)
open Restoration (err distE dy dw activeTime)
open Successive (Down Priority part sectionTree Kept Proper)
open Volume (paired tagged Realizes)
open SimpleGraph (edgeSet_mono Adj Reachable Walk isBridge_iff isAcyclic_iff_forall_adj_isBridge
  deleteEdges_adj)
variable {n k b i : ℕ} {a σ D Z d M C₀ ε β v : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {Λ : Finset ℝ} {F : FlowData a σ} {cal : Calibration F.base}
    {H : Full n} {o : Bool} {a₀ : Specification.Route w H} {x y z root : H.verts}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {V W : Set H.verts} {q : Branch H} {α : Orientation q}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {j : Ed a₀.q} {J₁ : Set PhasePoint} {L : Volume.Shell a₀.q}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
attribute [local instance high] Replay.liveEq

open Interior
open Measured (Data Ready anchor times points)
open Seeds (internal graphOf)
open Restoration (linkAt no_repeat)
variable {r C : ℝ} {l : ℕ}
open scoped CoulombR12.Volume
open Volume (laws)
open FirstEquality (power power_plus power_le)
open Seeds (Inner read)
open VelocityPath (Smooth Last factor)
variable {p : PhasePoint} {g g' : Ed a₀.q → RoughPin} {z₁ z₂ : PhasePoint}
    {J₀ : ℕ} {R Y : ℝ≥0∞} {ρ θ h : ℝ}
    (r₀ : Ready F w cal A Λ d M ε D Z v C₀ k b n J₁) (pr : Proper a₀.q.order)
    (cut : a₀.cut = none) (width : 2 ≤ C₀)
    (off : marks a₀ = ∅)
open RepeatPins (Trace Place endPin)
open VelocityVolume (area plain)
open RepeatMeasure (price)
open Returns (Weights Threshold)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {u : H.verts} {j₀ : Ed a₀.q}
    {chk : Comparison.Check F S c₀ d₁ D₁ 0 n}
    (site : Place a₀ x y u z j₀ j l)
    (cp : 0 ≤ C) (sc : RepeatHit.Size F w l n)

variable {U : Set (PhasePoint × Inner (internal a₀))}
    (m : MeasurableSet U) (len : a = A.Tbar)
    (live : ∀ p g z₁, z₁ ∈ sectionOf (internal a₀) U p g →
        Live F w cal A Λ β d M ε D Z v k b J₁ a₀ o L x p g z₁ ∧
        ∃ P, Trace F w A S C chk m₁ a₀ x y u z j₀ j p g P)
include r₀ pr width off site cp sc m len live

lemma choose_pin (g : Ed a₀.q → RoughPin) (p : PhasePoint) :
    lmarginal (laws w cal A v L a₀.F) {j}
      (fun g => volume (sectionOf (internal a₀) U p g)) g ≤
    Interior.size (Cuts.diameter A n v 1)*price F w A C n := by
  let f (u : RoughPin) := volume (sectionOf (internal a₀) U p (update g j u))
  have t : Measurable f := (measurable_slice m p).comp (measurable_update g)
  have ub (u : RoughPin) : f u ≤ Interior.size (Cuts.diameter A n v 1) :=
    Interior.fibre r₀ pr width site.left (fun z h => (live p _ z h).1)
  rw [lmarginal_singleton]
  change (∫⁻ u, f u ∂(laws w cal A v L a₀.F j)) ≤ _
  by_cases a : ∀ u, f u = 0
  · rw [funext a,lintegral_zero];exact bot_le
  push Not at a
  obtain ⟨u,q⟩ := a
  obtain ⟨z₁,z⟩ := nonempty_of_measure_ne_zero q
  obtain ⟨_,_,_,_,d₁,_⟩ := (live p _ z₁ z).1
  have no := plain off site.last.1
  let E := {u | f u ≠ 0}
  have me : MeasurableSet E := (measurableSet_eq_fun t measurable_const).compl
  refine le_trans (lintegral_mono (g:=E.indicator fun _ =>
    Interior.size (Cuts.diameter A n v 1)) ?_) ?_
  · intro u
    by_cases h : u ∈ E
    · rw [indicator_of_mem h];exact ub u
    rw [indicator_of_notMem h,show f u = 0 from not_ne_iff.mp h]
  rw [lintegral_indicator_const me]
  apply mul_le_mul_right
  refine measure (g:=g) (p:=p) (chk:=chk) (m₁:=m₁) r₀ off site cp sc len E
    (mt (d₁.real.pair_tag j) no) ?_
  intro a h
  obtain ⟨z₂,m⟩ := nonempty_of_measure_ne_zero h
  exact (live p _ z₂ m).2

end
end CoulombR12.RepeatVolume
