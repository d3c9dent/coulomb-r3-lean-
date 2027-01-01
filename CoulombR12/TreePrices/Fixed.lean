import CoulombR12.TreePrices.Slice
import CoulombR12.TreePrices.Unrestricted

/-! Conditional cost at every fixed pin assignment and phase, including zero root time. -/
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

variable (ok : Ready F S cal w A Λ c d D m C M₁ M K L n)
    (one : Witnesses F S w A Λ c d D m M₁ M K L n B₁ J₂ J₃ {s(x,y)} Q₀ anchor
      (Unmarked.event α root E))
    (ws : Witnesses F S w A Λ c d D m M₁ M K L n B₁ J₂ J₃ Q Q anchor
      (Unmarked.event α root E))
    (small : w.β ≤ Fan.β₀/4000)
    (fan : HasFan F S w A Λ c d D m M₁ M K L n M₀ B₁ J₂ J₃ Q anchor
      (Unmarked.event α root E))
    (hr : 0 < r) (size : packK (2*r) M₀ ≤ Q.card)

open TreeVolume (plant)
open Specified (slice frozen fee_eq)

def Anchored (J₄ : H.coe.Subgraph) (J₂ : SimpleGraph H.verts) (root : H.verts)
    (anchor : (H.verts → RoughPin) → Icc (-a) σ) :=
  ((∀ y, J₂.Adj root y → y ∈ J₄.verts) ∧
    ∀ p q, (∀ i ∈ J₄.verts, p i = q i) → anchor p = anchor q) ∨
  ∀ p, (anchor p).val = 0

include loc in
lemma stable (h : Anchored J₄ J₂ root anchor) :
    CoarseEstimates.Stable B₁ J₂ (outside J₄) anchor := by
  rcases h with ⟨home,eq⟩|zero
  · left
    constructor
    · intro y e
      rw [loc.start] at e
      exact not_not.mpr (home y e)
    · intro p q e
      exact eq p q fun i hi => e i (not_not.mpr hi)
  · exact Or.inr zero

include loc tree away home held area field ma me lo hi ok one path in
theorem fixed (edge : H.coe.Adj x y) (no : ¬ q₀.tree.Adj x y) (off : s(x,y) ∉ J₄.edgeSet)
    (lock : Anchored J₄ J₂ root anchor) (p : Ed q₀ → RoughPin) (z : PhasePoint) :
    sectionCost (ordinaryLaw w F.base A v q₀) D₀ E p z ≤
      Integrals.price F C (ceiling w F.base A) n H.edgeSet.ncard 1 := by
  have ord : ∀ j, IsFiniteMeasure (ordinaryLaw w F.base A v q₀ j) :=
    ordinary_finite lo hi ok.fees
  let a₀ := plant tree away p
  rw [fee_eq home tree held away area _ me p z a₀]
  have sub : roughPinSection (outside J₄) (frozen J₄ a₀)
      (Integrals.setAt (slice α D₀ p J₄ a₀ E) z) ⊆
      roughPinSection (outside J₄) (frozen J₄ a₀)
      (Integrals.setAt (Unmarked.event α root E) z) := fun _ f =>
    slice_subset tree away home held area p f
  refine (measure_mono sub).trans ?_
  have kp : 1 ≤ B₁.G.edgeFinset.card := by
    have f := B₁.tree.card_edgeFinset
    by_contra! e
    have := Fintype.card_le_one_iff_subsingleton.mp (show Fintype.card H.verts ≤ 1 by omega)
    exact edge.ne (Subsingleton.elim _ _)
  obtain ⟨μ,prob,fees⟩ := reference loc tree lo hi ok.fees ok.lim.length ok.size J₂
  have fin := vertex_finite (root:=root) (q₀:=q₀) tree lo hi ok.fees
  have l : Integrals.Laws B₁ J₂ (outside J₄) C (constant w F.base A) 3 F n
      (assign tree root (ordinaryLaw w F.base A v q₀)) μ := fun j _ h => fees j trivial h
  exact (CoarseEstimates.use_section ok.lim field l (vertex_mass tree lo hi ok.fees) ok.budget
    ma (Unmarked.event_meas α root me) one path (Specified.closed home tree held loc)
    (Specified.usable home tree held loc edge no off) kp (stable loc lock)
    (frozen J₄ a₀) z).trans (count loc F w A C 1)

end
end CoulombR12.TreePrices
