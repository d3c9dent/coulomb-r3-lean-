import CoulombR12.CycleStage.Sufficient

/-! A measurable test may forget the quantile windows. Reinsert the actual date into the central half to certify a reading. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleDates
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
open SimpleGraph
open PairStage (Funded Captured)
open Flight (adjusted)
open Seeds (Compatible Test)
open Interior (marks)
open Admission (ready Active)
open Allocation (Issued)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    {i₁ i₂ : ℕ} {E : Finset (Sym2 (Fin n))}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open ChordSection (Info)
open ChordReturn (scales)
open Passages (cell cell_spec)
open CycleStage (Entry)
open FirstEquality (Known Fixed mem_label fixed_edge)
open TreeVolume (project)
open Admission (Eligible)
open Reduction.Blocks (embedEdge)
open Spread (removed onEdges)
variable {p : Pins.Times n} {B : VlasovBackground} {l₀ : Sym2 (Fin n) → LocalEdge P}
    {j₀ : Sym2 (Fin n)} {J₀ : Pins.Request n} {Y₀ : Set (X × Pins.Times n)}

def keys (a₀ : Specification.Route w H) := Reduction.edges (graphOf a₀)

lemma member (m : j₀ ∈ keys a₀) : j₀ ∈ (graphOf a₀).edgeSet :=
  (Set.Finite.mem_toFinset _).mp m

lemma inside (m : j₀ ∈ keys a₀) : j₀ ∈ H.edgeSet := by
  have h := member m
  rw [graphOf,Subgraph.edgeSet_map] at h
  obtain ⟨e,u,rfl⟩ := h
  have s := a₀.J.edgeSet_subset u
  induction e using Sym2.inductionOn with | _ x y => exact s

lemma card : (keys a₀).card = (graphOf a₀).edgeSet.ncard := Reduction.card_edges _

def blank (a₀ : Specification.Route w H) : Pins.Request n :=
  ⟨a₀.i,keys a₀,fun _ => univ,a₀.q.order.paths⟩

def fill (a₀ : Specification.Route w H) (B : VlasovBackground) (A : Graph.Settings)
    (l₀ : Sym2 (Fin n) → LocalEdge P) (p : Pins.Times n) : Pins.Request n :=
  ⟨a₀.i,keys a₀,fun j => insert (p j) (Dates.middle B A (l₀ j)),a₀.q.order.paths⟩

def Good (a₀ : Specification.Route w H) (B : VlasovBackground) (A : Graph.Settings)
    (l₀ : Sym2 (Fin n) → LocalEdge P) (k : ℕ) (K : ℝ) (p : Pins.Times n) :=
  ∀ j ∈ keys a₀, Dates.governed B A w.p l₀ H k (blank a₀) j →
    Moments.Flexible B A K (l₀ j) (p j)

lemma fill_valid (h : Graph.Setup P) (hi : a₀.i ≤ w.g)
    (gap : Extraction.Gap B A w l₀ H a₀.i)
    (sz : (graphOf a₀).edgeSet.ncard ≤ b)
    (off : ∀ j ∈ (graphOf a₀).edgeSet, ¬Marks.marked B A.ψ (l₀ j)) :
    Dates.Valid B A w l₀ H b (fill a₀ B A l₀ p) := by
  refine ⟨hi,gap,card.le.trans sz,?_⟩
  intro j _ m
  let _ := (h.omega B A (l₀ j)).finite
  have pos : 0 < Dates.mass B A (l₀ j) := (h.omega B A _).pos
  refine ⟨off _ (member m),MeasurableSet.insert measurableSet_Icc _,?_⟩
  refine le_trans ?_ (measureReal_mono (subset_insert _ _))
  linarith [Dates.middle_mass h B A (l₀ j)]

lemma filled {cal : Calibration B} (lan : Moments.Lane cal A w Λ d M a₀.i P)
    {K : ℝ} (kp : 1 ≤ K) (h : Good a₀ B A l₀ k K p) :
    Moments.Compatible B A w K l₀ H k (fill a₀ B A l₀ p) := by
  intro j _ mem active s hs
  rcases hs with rfl|u
  · exact h j mem active
  exact Moments.flexible lan kp u

end
end CoulombR12.CycleDates
