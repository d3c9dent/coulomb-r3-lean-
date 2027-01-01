import CoulombR12.Admission.Build

/-! The tests at the actual stopping time are measurable on the initial sample space. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.LaunchCost
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {o : Bool}
    {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {q₀ : Branch H}

variable {η v C : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open TreeVolume (Ed Times label Orientation Away bridges lost taxCount discounted)
open FirstEquality (Ticket Tickets rank retained omitted mem_label chords)
open Successive (Proper)
open Coordinates.Range (Mode)
attribute [local instance high] Replay.liveEq
variable {G₀ M₀ g : ℕ} {q₁ : Branch H} {t₀ : H.verts → ℝ} {ξ : H.verts}
    {J₂ J₃ : SimpleGraph H.verts} {α : Orientation q₀}



open Reduction
variable {B₁ : CoulombR12.Route.Frame H.verts a σ}
    {Q₁ : Finset (Sym2 H.verts)} {t₁ : Times q₀}
    {ask : GroupSystem n → Times q₀ → Prop}
    {L : Volume.Shell q₀}
open SimpleGraph (Walk Adj isBridge_iff isAcyclic_iff_forall_adj_isBridge deleteEdges_adj)
open MixedPins (Placed)
open ForceTree (Chord ShortPath)


open TreeVolume (project Held)
open Specification (Lengths Routes)
open Volume (tagged paired)
open FirstEquality (coefficient)
open Coordinates.Range (LocalLock)
open Returns (Weights Threshold)
open CoulombR12.Comparison (monitor)
open Chords (inside outside)
variable {D₀ I₀ : Full n} {J₄ : H.coe.Subgraph} {ξ₀ : J₄.verts}
    {a₀ : Specification.Route w H}
    {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ C₀ L₀ θ : ℝ} {m₁ : ℕ} {J₁ : Set PhasePoint}
    {R : Set (State n × Times a₀.q)} {f : State n × Times a₀.q → ℝ≥0∞}
    {L₁ : Volume.Shell a₀.q} {X₀ : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀}
    {x₁ : X₀} {E : Set (State n × Pins.Times n)}
open scoped CoulombR12.Volume

open TreeVolume (Config pack Cell observedTimes)
open FirstEquality (picture code picture_meas code_meas)
open Restriction (localCost)
open MixedPins (equal)
variable {s : ℝ} {D₂ : Finset (Ed q₀)}
    {ν : Ed q₀ → Measure RoughPin}
    {p₀ p₁ : Ed q₀ → RoughPin} {z : PhasePoint}
    {X₁ X₂ : Config (Ed q₀)}

open FirstEquality (fixed_edge)
open Specification (Seat)
variable {p₂ : Seat a₀} 
    {t₁ : Times a₀.q} {U₁ : Set (Ed a₀.q)} {x₂ : State n}
    {p₂' : Ed a₀.q → RoughPin} {z₁ : PhasePoint}
open TreeVolume (scene Related)
open Volume (Realizes)
open Specification (omittedIntegral probabilities stitch)
open Selection (Codes decode)
open Counting (feasible)
variable {T₀ : Set (Pins.Times n)} {B₀ : ℝ≥0∞}
    {S : Finset (Ed a₀.q)} {l : Codes a₀.q a₀.F} {p : 0 < (n:ℝ)}
open Seeds (Test Accepted Compatible internal read Inner observe graphOf)
open FirstEquality (Known project_meas)
open Measured (times points Data Ready)
variable {J₀ : ℕ} {root : H.verts}
  {T₁ : Set (X₀ × Pins.Times n)} {U : Volume.Shell a₀.q → Config (Ed a₀.q) → ℝ≥0∞}
  {Y W₂ K₂ : ℝ≥0∞} {R₂ : (Ed a₀.q → RoughPin) → Set PhasePoint}
open Flight (Fails Light cost gap endpoint little Billed tolerance)
open Monitor (h₀)
open LaunchTest (fine coarse)
open Admission (Result Active Reaches domain cap)
open FirstEquality (power power_plus power_le fixed_label)
variable {i₀ j₀ : Fin n} {χ : ℝ} {E₁ : Set PhasePoint} {c c₁ : ℝ}
    {j₂ : Ed a₀.q} {m : ℕ}
attribute [local irreducible] Density.move

def start (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (x : X₀) : Free n := ⟨x.val,(obs.good x).free⟩

variable (len : a = A.Tbar) (cp : 0 < c₀) (dn : 0 ≤ D₁)

include cp dn in
lemma failed (i : Fin n) (p : ℝ) :
    Known fun x => Fails F S₀ c₀ d₁ D₁ m₁ (start obs x) i (obs.paths x).t₁ p := by
  have u : Measurable (start obs) := measurable_subtypeVal.subtype_mk
  have mt : Measurable fun x => (obs.paths x).t₁ := by
    simp_rw [←obs.stop]; exact obs.clock.comp measurable_subtypeVal
  exact u.prodMk mt (LaunchTest.sample_closed F.toDensity F.origin.2 i
    (CoulombR12.Comparison.range F S₀ cp n 2 (by decide)) dn m₁ d₁ p
    (LaunchTest.tolerance n)).measurableSet

include len in
lemma physical (ne : i₀ ≠ j₀) :
    Measurable fun x => bulkWeight (obs.paths x) σ A.A i₀ j₀ := by
  have s := Draws.book obs len
  have u := fixed_label obs.hn obs.hc (j:=s(i₀,j₀)) (by simpa using ne)
  have e (x : X₀) := Graph.reads (s.setup x) (B:=F.base) (s.read.endT x) A obs.hn (obs.hc x)
      i₀ j₀ ne
  convert s.mass u using 1
  exact funext e

def middle (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (i : Fin n) (χ : ℝ) (x : X₀) :=
  Light (obs.paths x) σ A i χ ∧ Fails F S₀ c₀ d₁ D₁ m₁ (start obs x) i (obs.paths x).t₁ (fine n)

def heavy (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (a₀ : Specification.Route w H) (x : X₀) :=
  Fails F S₀ c₀ d₁ D₁ m₁ (start obs x) a₀.ξ.val.val (obs.paths x).t₁ (coarse n) ∧
    ∃ j ∈ internal a₀, (n:ℝ)^(1-h₀) ≤ Graph.values F.base A (labels obs.hn (obs.hc x)) (label a₀.q j) ∧
      ∀ y, a₀.ξ.val.val ≠ y → Primitive.high Primitive.full (obs.paths x) σ A a₀.ξ.val.val y →
        s(a₀.ξ.val.val,y) = label a₀.q j

include len cp dn in
lemma middle_known (i : Fin n) (χ : ℝ) : Known (middle obs i χ) := by
  refine Known.both ?_ (failed (obs:=obs) cp dn _ _)
  exact Known.each fun j ne => Known.le (physical (obs:=obs) len ne) measurable_const

include len cp dn in
lemma heavy_known (a₀ : Specification.Route w H) : Known (heavy obs a₀) := by
  have s := Draws.book obs len
  refine (failed (obs:=obs) cp dn _ _).both (Known.take fun j _ => ?_)
  refine (Known.le measurable_const
    (s.mass (fixed_edge obs.hn obs.hc (mem_label a₀.span j)))).both ?_
  refine Known.each fun y ne => Known.imp ?_ (Known.const _)
  exact Known.lt (s.read.number.pow_const _) (physical (obs:=obs) len ne)

end
end CoulombR12.LaunchCost
