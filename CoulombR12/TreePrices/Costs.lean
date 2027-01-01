import CoulombR12.TreePrices.Admission

/-! Full and conditional bounds after summing over all hard-set choices. -/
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
include loc tree away field lo hi ok

theorem full_cost (h : Tested F S w A Λ c d D m M₁ M K L n α root B₁
    (fun _ _ _ _ => True) E) :
    ((Measure.pi (ordinaryLaw w F.base A v q₀)).prod volume) E ≤
      cost (amount F w A C) n H.edgeSet.ncard 1 := by
  obtain ⟨U,inc,pieces⟩ := h
  refine total _ U inc ?_
  intro i live
  obtain ⟨mu,x,y,J,J',Q,t,_,_,_,mt,k,g⟩ := pieces i live
  exact single loc tree away field mt mu lo hi k ok g

theorem packed_cost (small : w.β ≤ Fan.β₀/4000) (hr : 0 < r)
    (h : Packed F S w A Λ c d D m M₁ M K L n M₀ r α root B₁ E) :
    ((Measure.pi (ordinaryLaw w F.base A v q₀)).prod volume) E ≤
      cost (amount F w A C) n H.edgeSet.ncard r := by
  obtain ⟨U,inc,pieces⟩ := h
  refine total _ U inc ?_
  intro i live
  obtain ⟨mu,J,J',Q,t,k,mt,g,h⟩ := pieces i live
  exact many loc tree away field mt mu lo hi ok g small h hr k

include home held area in
theorem exterior_cost (h : Tested F S w A Λ c d D m M₁ M K L n α root B₁
    (Exterior J₄ root) E) (p : Ed q₀ → RoughPin) (z : PhasePoint) :
    sectionCost (ordinaryLaw w F.base A v q₀) D₀ E p z ≤
      cost (amount F w A C) n H.edgeSet.ncard 1 := by
  obtain ⟨U,inc,pieces⟩ := h
  let V := fun i => {y : ↥(D₀ᶜ) → RoughPin | (updateFinset p D₀ᶜ y,z) ∈ U i}
  unfold sectionCost
  refine total _ V ?_ ?_
  · intro y e
    obtain ⟨i,h⟩ := mem_iUnion.mp (inc e)
    exact mem_iUnion.mpr ⟨i,h⟩
  · rintro i ⟨y,hy⟩
    obtain ⟨mu,x₀,y₀,J,J',Q,t,edge,no,⟨off,lock⟩,mt,k,g⟩ :=
      pieces i ⟨(updateFinset p D₀ᶜ y,z),hy⟩
    exact fixed loc tree away home held area field mt mu lo hi k ok g edge no off lock p z

end
end CoulombR12.TreePrices
