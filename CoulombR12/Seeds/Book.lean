import CoulombR12.Seeds.Route
import CoulombR3.Section3.SeedMarkov

/-! A finite collection of tests fixed before the history-dependent assignments. -/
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
open FirstEquality (Known forget)
open MixedPins (graph)
open Selection (Subtree edges_inj levels count Scale get shell)
open Restriction (Prepared Plan Majorant)
variable (prep : Prepared F w cal₀ A Λ d M ε D Z v C₀ C L₀ k b n J₁)
    (pay : Selection.Survey F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ G₀ m₁ M₀ J₁ obs)
    {acc : Accepted F w cal₀ A Λ β d M ε D Z k b a₀ u hn hc t₁}
variable {v₁ : Times a₀.q}
    (hit : event obs cal₀ d M ε k b a₀ u S J₂ J₃ L₁ P v₁)
    (opt : Plain.Options F S₀ w cal₀ A Λ d M ε D Z c₀ d₁ D₁ v C₀ C L₀ k b m₁ r n J₁)
    (loc : Placed B₁ a₀.q a₀.origin)
open Stamped (taxes)
open Unmarked (back)
open TreeVolume (internal_iff)
open Measured (times)
variable (room : Room w A) (a₁ : Accepted F w cal₀ A Λ β d M ε D Z k b a₀ u hn hc t₁)
    (off : ∀ j ∉ internal a₀, ¬tagged a₀.F a₀.q j)
    (m₀ : s(x,y) ∈ chords a₀.q) (no : s(x,y) ∉ a₀.J.edgeSet)
open FirstEquality (power power_le power_times power_zero power_plus power_one)
open Ranks (total top)
open Stamped (ordinaryCost stampedCost)
open Volume (laws ceiling payment)
open CoulombR12.Tree (d₀)
open Initial (ud)
open Restriction (factor)
variable {J₀ : ℕ} {c₂ : ℝ≥0∞}
variable (valid : u.Valid obs cal₀ d M ε k b)
    (sub : R ⊆ forget a₀.q '' part obs a₀ S J₂ J₃ L₁ u)
    (rec₁ : recorded (internal a₀) (boxScaleP0 n v) (u.upper L₁) h₂)
    (mr : MeasurableSet R) (mh : Measurable h₂)
    (small : (graphOf a₀).edgeSet.ncard ≤ J₀)

open Specification (Cases)
variable {sizes : Full n → ℕ} {idx : Fin (sizes H)}

/-- The upper graph size used for the seed selection can exceed the local test depth. -/
structure Panel (F : FlowData a σ) (S₀ : Threshold W₀ (Initial.law F.extended))
    (w : Coordinates.Range) (cal₀ : Calibration F.base) (A : Graph.Settings)
    (Λ : Finset ℝ) (β d M ε D Z c₀ d₁ D₁ v C₀ C L₀ η : ℝ) (k b m₁ r M₀ : ℕ)
    (J₁ : Set PhasePoint)
    (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀) : Prop where
  opt : Plain.Options F S₀ w cal₀ A Λ d M ε D Z c₀ d₁ D₁ v C₀ C L₀ k (b+1) m₁ r n J₁
  survey : Selection.Survey F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ (lim w.g k η) m₁ M₀ J₁ obs
  tests : Pruning.Tests w β k
  trees : Pruning.SmallTrees w D Z k n
  eta : η ≤ w.p.nu
  du : D ≤ 1
  room : Room w A

abbrev Book (w : Coordinates.Range) (sizes : Full n → ℕ) :=
  (j : Cases w n sizes) → Test j.1.2

def Book.Costs (G : Book w sizes)
    (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (cal₀ : Calibration F.base) (d M ε θ v : ℝ) (k b : ℕ) (K : ℝ≥0∞) :=
  ∀ j, (G j).Valid obs cal₀ d M ε k (b+1) ∧ (G j).Costs (F:=F) cal₀ A θ v K

def Test.Captures (u : Test a₀)
    (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (d M v : ℝ) (k b : ℕ) (x : X₀) (B₀ : ℝ≥0∞) :=
  ∃ J : Pins.Request n, J.slot = a₀.i ∧
    Dates.Valid F.base A w (labels obs.hn (obs.hc x)) H b J ∧
    u.Transfer F.base A M v obs.hn (obs.hc x) x.val
      (useTimes w F.base A d M Z k b obs.hn (obs.hc x) H J) B₀

def Book.Covers (G : Book w sizes)
    (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (cal₀ : Calibration F.base) (d M ε v : ℝ) (k b : ℕ) (x : X₀)
    (D₀ H : Full n) (idx : Fin (sizes H)) (B₀ : ℝ≥0∞) :=
  H ∈ pool w F.base A ε D Z obs.hn (labels obs.hn (obs.hc x)) D₀ →
    ∃ (ξ : (D₀.comap H.hom).verts) (cut : Option (Sym2 (D₀.comap H.hom).verts)),
    Allowed F.base A obs.hn (obs.hc x) cut ∧
    ∀ a₀ : Specification.Route w H, a₀.mode = .specified (D₀.comap H.hom) ξ cut →
      Compatible w F.base A β k obs.hn (obs.hc x) a₀ →
      Response.Sample F w cal₀ A Λ β d M ε D Z H obs.hn (obs.hc x) →
      Extraction.Gap F.base A w (labels obs.hn (obs.hc x)) H a₀.i →
      (G ⟨⟨H,a₀⟩,idx⟩).Captures obs d M v k b x B₀

def Book.Admits (G : Book w sizes)
    (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (cal₀ : Calibration F.base) (d M ε v η : ℝ) (k b : ℕ) (x : X₀) :=
  ∃ (ι : Type) (_ : Fintype ι) (weight : ι → ℝ≥0∞) (D₀ : ι → Full n)
      (assign : ∀ H : Full n, Fin (sizes H) → Option ι),
    1 ≤ ∑ o, weight o ∧ ∀ o,
      (∃ I₀, Grown w F.base A β η k (labels obs.hn (obs.hc x)) I₀ (D₀ o)) ∧
      ∀ H : Full n, D₀ o ≤ H → ∃ idx, assign H idx = some o ∧
        G.Covers obs cal₀ d M ε v k b x (D₀ o) H idx (weight o)

end
end CoulombR12.Seeds
