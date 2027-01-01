import CoulombR12.TreePrices.Boards

/-! Admitting configurations, exterior tests and packing for Proposition p:usecoarse. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TreePrices
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Reduction.Blocks Coordinates.Replay
open Passages Passages.Angles Returns
open Coordinates.Range (Branch)
open TreeVolume (Ed Orientation Away Config assign incoming Held outside)
open MixedPins (Placed)
open Volume (ordinaryLaw constant extent ceiling OrdinaryFees)
open Restriction (sectionCost)
open CoulombR3.Section4.Marginal (Free)
open Integrals (Parameters Sample Witnesses HasFan)
open scoped CoulombR12.Volume
attribute [local irreducible] Density.move Force.go
set_option maxRecDepth 4096

variable {n m r M₀ : ℕ} {a σ c d D M₁ C M K L v : ℝ} {F : FlowData a σ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {cal : Calibration F.base} {Y : ∀ n, Set (State n)}
    {H : Full n} {q₀ : Branch H} {α : Orientation q₀} {root x y : H.verts}
    {B₁ : Route.Frame H.verts a σ} {J₂ J₃ : SimpleGraph H.verts} {J₄ : H.coe.Subgraph}
    {Q Q₀ : Finset (Sym2 H.verts)} {D₀ : Finset (Ed q₀)}
    {anchor : (H.verts → RoughPin) → Icc (-a) σ}
    {E : Set (Config (Ed q₀))}
    (loc : Placed B₁ q₀ root) (tree : q₀.tree.IsTree) (away : Away α root)
    (home : root ∈ J₄.verts) (held : Held tree J₄)
    (area : ∀ j : Ed q₀, j ∈ D₀ ↔ j.val ∈ J₄.edgeSet)
    (field : B₁.B = Window.canonical F.toDensity) (ma : Measurable anchor) (me : MeasurableSet E)
    (lo : 0 ≤ v) (hi : v ≤ 1/18)
    (path : B₁.G.dist x y < 8 → s(x,y) ∈ Q₀)

/-- The finite hard-set choice may be appended before compact restriction.
The event to be bounded can be any subset of the union of these projections. -/
def Cover (q : Branch H) (E : Set (Config (Ed q))) (P : Set (Config (Ed q)) → Prop) :=
  ∃ U : Boards q → Set (Config (Ed q)), E ⊆ ⋃ i, U i ∧
    ∀ i, (U i).Nonempty → MeasurableSet (U i) ∧ P (U i)

/-- The tests and the pin constraints are imposed in the very same history.
A chord of length at least eight needs no short-path constraint. -/
def Tested (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (w : Coordinates.Range) (A : Graph.Settings) (Λ : Finset ℝ)
    (c d D : ℝ) (m : ℕ) (M₁ M K L : ℝ) (n : ℕ)
    {H : Full n} {q : Branch H} (α : Orientation q)
    (root : H.verts) (b : Route.Frame H.verts a σ)
    (mask : H.verts → H.verts → SimpleGraph H.verts →
      ((H.verts → RoughPin) → Icc (-a) σ) → Prop)
    (E : Set (Config (Ed q))) :=
  Cover q E fun U =>
    ∃ (x y : H.verts) (J J' : SimpleGraph H.verts)
      (Q₀ : Finset (Sym2 H.verts)) (t : (H.verts → RoughPin) → Icc (-a) σ),
    H.coe.Adj x y ∧ ¬q.tree.Adj x y ∧ mask x y J t ∧ Measurable t ∧
    (b.G.dist x y < 8 → s(x,y) ∈ Q₀) ∧
    Witnesses F S w A Λ c d D m M₁ M K L n b J J' {s(x,y)} Q₀ t
      (Unmarked.event α root U)

def Exterior (J₄ : H.coe.Subgraph) (root x y : H.verts) (J : SimpleGraph H.verts)
    (t : (H.verts → RoughPin) → Icc (-a) σ) :=
  s(x,y) ∉ J₄.edgeSet ∧ Anchored J₄ J root t

/-- The collection of chords can be chosen separately for each piece.
It suffices to impose the fan property on a single witnessing sample in
each nonempty piece. -/
def Packed (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (w : Coordinates.Range) (A : Graph.Settings) (Λ : Finset ℝ)
    (c d D : ℝ) (m : ℕ) (M₁ M K L : ℝ) (n : ℕ) (M₀ r : ℕ)
    {H : Full n} {q : Branch H} (α : Orientation q)
    (root : H.verts) (b : Route.Frame H.verts a σ)
    (E : Set (Config (Ed q))) :=
  Cover q E fun U =>
    ∃ (J J' : SimpleGraph H.verts) (Q : Finset (Sym2 H.verts))
      (t : (H.verts → RoughPin) → Icc (-a) σ),
    packK (2*r) M₀ ≤ Q.card ∧ Measurable t ∧
    Witnesses F S w A Λ c d D m M₁ M K L n b J J' Q Q t (Unmarked.event α root U) ∧
    HasFan F S w A Λ c d D m M₁ M K L n M₀ b J J' Q t (Unmarked.event α root U)

lemma same_cover (q : Branch H) (E : Set (Config (Ed q))) (P : Set (Config (Ed q)) → Prop)
    (me : MeasurableSet E) (h : P E) : Cover q E P :=
  ⟨fun _ => E,fun _ m => mem_iUnion.mpr ⟨fun _ => (false,false),m⟩,fun _ _ => ⟨me,h⟩⟩

end
end CoulombR12.TreePrices
