import CoulombR12.CycleSeat.Coordinates

/-! Verify the graph size, the omitted edge, and all density hypotheses on the actual route. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleSeat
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
open CycleDates (Found dates domain keys)
open Interior (innerLaw)
open RootMove (Space recorded)
open TreeVolume (pack Config)
open Restriction (localCost)
open Specification (Seat)
open Selection (decode)
variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
  {K K₁ K₂ κ : ℝ≥0∞} {ι : Type} [Fintype ι]
open CycleBill (Point Bound)
open Specification (omittedIntegral stitch probabilities project_stitch)
open FirstEquality (Rest)
variable {u u₁ u₂ : Point obs cal d M ε v η k b a₀ → Prop}
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (caps : 4*w.α < min A.κ (10*A.a))
    (full : lim w.g k η ≤ b)
    (pr : Successive.Proper a₀.q.order)
open Specification (Core twig)
open Spread (actualLayout record loose side spread)
open TreeVolume (pinLaw integrate infR spanR)
open CycleChance (Cover normal)
variable {pair : a₀.J.verts × a₀.J.verts} {G₀ R Q₁ L₀ Y ξ δ₁ p₀ q₀ : ℝ}
  {D₀ : Set PhasePoint} {l : ℕ}
  (ep : 0 < η) (z : Entry obs cal ε η k a₀)

def radius (F : FlowData a σ) (w : Coordinates.Range) := spanR F.base w.β
def factor (F : FlowData a σ) (w : Coordinates.Range) := 2*(radius F w+4)

def ticket (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (G₀ R Q₁ ξ η : ℝ) (k n : ℕ) :=
  CycleRate.total a σ G₀ R Q₁ n (factor F w) (Spread.fee n σ a A.A (radius F w)) ξ
    (lim w.g k η + 1)

structure Setup (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (G₀ R Q₁ ξ v : ℝ) (D₀ : Set PhasePoint) (n : ℕ) : Prop where
  len : A.Tbar = a
  sample : Spread.Sample n (infR F.base w.β) (radius F w) σ a A.A
  lo : (n:ℝ)⁻¹ ≤ boxScaleP0 n v
  hi : boxScaleP0 n v ≤ 1
  cap : CycleDensity.maxScale (factor F w) (radius F w) ≤ Q₁
  data : ∀ δ, 0 < δ → δ ≤ 1 → CycleRate.Input F G₀ δ R Q₁ ξ D₀ n

include z in
lemma size : Fintype.card a₀.J.verts ≤ lim w.g k η + 1 :=
  Specification.Route.inside_size z.small

lemma mem (ch : loose a₀ pair) : side a₀ pair ∈ (graphOf a₀).edgeSet := by
  rw [graphOf,Subgraph.edgeSet_map]
  exact ⟨s(pair.1.val,pair.2.val),ch.1,rfl⟩

include z in
lemma fits (g : Setup F w A G₀ R Q₁ ξ v D₀ n) (i : Core a₀.q a₀.J) :
    CycleDensity.Fits n (radius F w) σ a (Spread.fee n σ a A.A (radius F w))
      (bill w cal A v a₀ L i) := by
  obtain ⟨t,p⟩ := IntervalPermit.unmarked z.co z.plain i.val ((Chords.inside_mem _).mpr i.property)
  have e : bill w cal A v a₀ L i = Volume.ordinary w F.base A v a₀.q i.val := by
    funext y
    rw [bill,Volume.tariff,ite_eq_right p,ite_eq_right t]
  rw [e]
  unfold Volume.ordinary Volume.bridgePin Volume.basicPin
  rw [g.len]
  split
  · exact CycleDensity.bridge_fit g.sample (F.haT.trans F.hT) g.lo g.hi
  exact CycleDensity.basic g.sample

end
end CoulombR12.CycleSeat
