import CoulombR12.Seeds.Test

/-! Uniform projection and comparison for original or recombined times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Seeds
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
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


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
variable {D₀ I₀ : Full n} {J₄ : H.coe.Subgraph} {ξ₀ : J₄.verts} {cut : Option (Sym2 J₄.verts)}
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
    {X₁ X₂ : Config (Ed q₀)} {h₀ h₁ : Config (Ed q₀) → ℝ≥0∞}
open MixedPins (totalPrice weakPrice)
open FirstEquality (fixed_edge)
open Specification (Seat)
variable {p₂ : Seat a₀} {h : Config (Ed a₀.q) → ℝ≥0∞}
    {t₁ : Times a₀.q} {U₁ : Set (Ed a₀.q)} {x₂ : State n}
    {p₂' : Ed a₀.q → RoughPin} {z₁ : PhasePoint}
open TreeVolume (scene Related)
open Volume (Realizes)
open Specification (omittedIntegral probabilities stitch)
open Selection (Codes decode)
open Counting (feasible)
variable {T₀ : Set (Pins.Times n)} {B₀ : ℝ≥0∞}
    {S : Finset (Ed a₀.q)} {l : Codes a₀.q a₀.F} {p : 0 < (n:ℝ)}
variable {u : Test a₀} {h₂ : Config (Ed a₀.q) → ℝ≥0∞}
    {x₂' : State n} {μ₁ : Sym2 (Fin n) → Measure ℝ}

lemma law (a₀ : Specification.Route w H) (x : X₀) :
    Measure.pi (Draws.kernel obs M a₀.i a₀.q x.val) =
      treeLaw w F.base A M a₀ obs.hn (obs.hc x) := by
  unfold treeLaw
  exact congrArg Measure.pi (funext fun j => Draws.assigned obs M a₀.i a₀.q x j)

/-- One and the same null set works for every choice of the original restriction and weight. -/
lemma transport (sch : Dates.Schedule cal₀ A w.p d M (obs.paths x₁))
    (valid : u.Valid obs cal₀ d M ε k b)
    (shell : Volume.OnShell L₁ a₀.F obs.hn (obs.hc x₁))
    (rec₁ : recorded (internal a₀) (boxScaleP0 n v) (u.upper L₁) h₂)
    (mr : MeasurableSet R) (cov : Draws.covers a₀.q u.event R x₁.val)
    (tr : u.Transfer F.base A M v obs.hn (obs.hc x₁) x₁.val T₀ B₀) :
    (∫⁻ t, raw w F.base A M a₀ obs.hn (obs.hc x₁) T₀ B₀ t
      ∂treeLaw w F.base A M a₀ obs.hn (obs.hc x₁)) ≤
    portion obs M a₀ R (testValue obs u.seat h₂) x₁.val := by
  rw [portion,law]
  obtain ⟨W,le,maj⟩ := tr
  let μ := clocks w F.base A M a₀ obs.hn (obs.hc x₁)
  have : ∀ j, IsFiniteMeasure (μ j) := Chords.clock_finite sch.setup F.base A w a₀.i M _
  have ac : Pins.timeProduct μ H ≪ Draws.reference n := Draws.time_ac
    (obs.first x₁).orbit.physical sch.setup (sch.stop.trans F.base.hT_le_one)
    F.base A w a₀.i M H _
  refine le.trans (lintegral_mono_ae ?_)
  filter_upwards [coverage a₀.span (clocks_pos sch a₀) ac cov u.borel mr] with t h
  by_cases q : W t = 0
  · exact q.le.trans bot_le
  obtain ⟨e,z⟩ := maj t q
  rw [Set.indicator_of_mem (h e)]
  obtain ⟨s,m,rfl⟩ := complete e
  obtain ⟨x,p,r⟩ := valid _ _ m
  obtain rfl := Subtype.ext p
  exact compare rec₁ _ r.real (z L₁ shell)

theorem compare_term (sch : Dates.Schedule cal₀ A w.p d M (obs.paths x₁))
    (valid : u.Valid obs cal₀ d M ε k b)
    (shell : Volume.OnShell L₁ a₀.F obs.hn (obs.hc x₁))
    (rec₁ : recorded (internal a₀) (boxScaleP0 n v) (u.upper L₁) h₂)
    (mr : MeasurableSet R) (cov : Draws.covers a₀.q u.event R x₁.val)
    (c : Compatible w F.base A β k obs.hn (obs.hc x₁) a₀)
    (zeta : A.ζ = w.ζ) (mt : MeasurableSet T₀) (e : J.slot = a₀.i)
    (tr : u.Transfer F.base A M v obs.hn (obs.hc x₁) x₁.val T₀ B₀) :
    contribution w F.base A ε M obs.hn (obs.hc x₁) (graphOf a₀) H J T₀ B₀ ≤
      price ε a₀ * portion obs M a₀ R (testValue obs u.seat h₂) x₁.val :=
  (integrate sch c zeta mt e).trans (mul_le_mul_right (transport sch valid shell rec₁ mr cov tr) _)

end
end CoulombR12.Seeds
