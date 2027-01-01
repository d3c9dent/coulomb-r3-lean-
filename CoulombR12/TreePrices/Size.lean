import CoulombR12.TreePrices.EdgeLaw

/-! A live test forces a nontrivial tree. The constant is raised to the size of the original graph. -/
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

lemma positive {Z₀ : Set ((H.verts → RoughPin) × PhasePoint)}
    (ws : Witnesses F S w A Λ c d D m M₁ M K L n B₁ J₂ J₃ Q Q₀ anchor Z₀)
    (hit : Q.Nonempty) (live : Z₀.Nonempty) : 1 ≤ B₁.G.edgeFinset.card := by
  obtain ⟨⟨p,z⟩,e⟩ := live
  obtain ⟨_,_,_,_,_,q⟩ := ws p z e
  by_contra! no
  have f := B₁.tree.card_edgeFinset
  have := Fintype.card_le_one_iff_subsingleton.mp (show Fintype.card H.verts ≤ 1 by omega)
  obtain ⟨i,h⟩ := hit
  induction i using Sym2.ind with
  | _ v z => exact (q.tested v z h).ne (Subsingleton.elim _ _)

include loc in
lemma count (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (C : ℝ) (r : ℕ) :
    Integrals.price F C (ceiling w F.base A) n B₁.G.edgeFinset.card r ≤
      Integrals.price F C (ceiling w F.base A) n H.edgeSet.ncard r := by
  have upper : q₀.tree ≤ H.coe := restoreBridges_le ..
  have e : B₁.G.edgeFinset.card ≤ H.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset,SimpleGraph.coe_edgeFinset,loc.graph]
    exact (Set.ncard_le_ncard (SimpleGraph.edgeSet_mono upper)).trans_eq (coe_edgeSet_ncard H)
  exact mul_le_mul_left (pow_le_pow_right₀
    (ENNReal.one_le_ofReal.mpr (Integrals.factor_ge _ _ (le_max_left ..))) e) _

lemma pack_pos (size : packK (2*r) M₀ ≤ Q.card) : Q.Nonempty := by
  unfold packK at size
  exact Finset.card_pos.mp (by omega)

end
end CoulombR12.TreePrices
