import CoulombR12.Selection.Shell

/-! Counting two subgraphs and a weak-edge subset without labelling unrelated pairs. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Selection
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
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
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
    {a₀ : Ticket w g H}


open Reduction
variable {B₁ : CoulombR12.Route.Frame H.verts a σ}
    {Q₁ : Finset (Sym2 H.verts)} {t₁ : Times q₀}
    {ask : GroupSystem n → Times q₀ → Prop}
    {L : Volume.Shell q₀}
open SimpleGraph (Walk Adj isBridge_iff isAcyclic_iff_forall_adj_isBridge deleteEdges_adj)
open MixedPins (Placed)
open ForceTree (Chord ShortPath)

open TreeVolume (project)
open MixedPins (graph)
open Returns (Weights Threshold)
open CoulombR12.Comparison (monitor)
open Volume (Realizes paired tagged)
variable {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ C₀ L₀ : ℝ} {m₁ : ℕ} {S : Finset (Ed a₀.q)} {J₁ : Set PhasePoint}
    {v₀ : Times a₀.q} {τ : State n → ℝ} {Ω : State n → Ed a₀.q → Measure ℝ}
    {R : Set (State n × Times a₀.q)} {f : State n × Times a₀.q → ℝ≥0∞}
    {L₁ : Volume.Shell a₀.q}

open Plain (Compatible Dense Options Hit Joint)
open FirstEquality (Known forget boundAt)
open Draws (kernel sectionMass)
open scoped CoulombR12.Volume
variable {X₀ : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀}
    {x₁ : X₀} {E : Set (State n × Pins.Times n)}


abbrev Subtree (q : Branch H) := {J : SimpleGraph H.verts // J ≤ q.tree}

def edgesOf (q : Branch H) (G : Subtree q) : Finset (Ed q) :=
  Finset.univ.filter fun j => j.val ∈ G.val.edgeSet

lemma edges_inj (q : Branch H) : Injective (edgesOf q) := by
  intro I J h
  apply Subtype.ext
  apply SimpleGraph.ext
  funext x y
  apply propext
  by_cases m : q.tree.Adj x y
  · have t : (⟨s(x,y),m⟩ : Ed q) ∈ edgesOf q I ↔ (⟨s(x,y),m⟩ : Ed q) ∈ edgesOf q J := by rw [h]
    simpa [edgesOf] using t
  exact iff_of_false (fun i => m (I.2 i)) (fun i => m (J.2 i))

abbrev Masks (a₀ : Ticket w g H) :=
  Finset (Ed a₀.q) × Subtree a₀.q × Subtree a₀.q × Codes a₀.q a₀.F

def count (w : Coordinates.Range) (q : Branch H) := 8^Fintype.card (Ed q) * levels n^(2*w.g)

lemma count_le (a₀ : Ticket w g H) (l : (Anchors.marks a₀.q a₀.F).card ≤ w.g) :
    Fintype.card (Masks a₀) ≤ count w a₀.q := by
  have c := Fintype.card_le_of_injective _ (edges_inj a₀.q)
  rw [Fintype.card_finset] at c
  simp only [Masks,Codes,Scale,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_fin,Fintype.card_finset,count]
  have p : 1 ≤ levels n := Nat.succ_pos _
  have e : (levels n * levels n) ^ (Anchors.marks a₀.q a₀.F).card ≤ levels n ^ (2*w.g) := by
    rw [← sq,←pow_mul]
    exact Nat.pow_le_pow_right p (Nat.mul_le_mul_left _ l)
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul c (Nat.mul_le_mul c e))) ?_
  rw [← mul_assoc,←mul_assoc,←mul_pow,←mul_pow]
  exact le_rfl

end
end CoulombR12.Selection
