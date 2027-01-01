import CoulombR12.CoarseEstimates.Fixed
import CoulombR12.Specified.Exterior
import CoulombR3.Section3.CoarseCost

/-! Uniform choices for Proposition p:usecoarse, with unmarked edge laws and no weight ratios. -/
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

/-- Uniform inputs at the physical edge laws, before a tree, a choice of
hard edges, a tested chord, a pin event or a fixed fibre has been selected. -/
structure Ready (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (cal : Calibration F.base) (w : Coordinates.Range) (A : Graph.Settings) (Λ : Finset ℝ)
    (c d D : ℝ) (m : ℕ) (C M₁ M K L : ℝ) (n : ℕ) : Prop where
  lim : ForceTree.Limits F cal w A Λ C M₁ M K L n
  size : extent w F.base ≤ ForceTree.window F C
  fees : OrdinaryFees w F.base A n
  budget : Short.Estimates.{0} F S cal w A c d D m C (Primitive.cap F C)
    (ForceTree.window F C) (constant w F.base A) (ceiling w F.base A) 3
    (ForceTree.region F C) n

theorem thresholds (par : Parameters F S w A c d D m M₀ Y)
    (supply : cal.Supply.{0} w.β) (len : a = A.Tbar)
    (small : Initial.fineMark A.ψ) (eps : cal.tol ≤ A.ε)
    (pos : ∀ x ∈ Λ, 0 < x) (cen : 0 ≤ M₁) :
    ∀ᶠ C : ℝ in atTop, ∀ (M K L : ℝ), 0 ≤ K → 0 ≤ L →
    ∀ᶠ n : ℕ in atTop, Ready F S cal w A Λ c d D m C M₁ M K L n := by
  filter_upwards [par.thresholds.{0} supply len small eps pos cen,
    eventually_ge_atTop (extent w F.base / 2 - (F.base.C0+1+F.C))] with C h g M K L kp lp
  filter_upwards [h M K L (constant w F.base A) (ceiling w F.base A) 3 kp lp
    (le_max_left ..) (le_max_left ..) (by norm_num), Volume.ordinary_fees w F.base A] with n b t
  exact ⟨b.1,by unfold ForceTree.window Primitive.cap; linarith,t,b.2⟩

end
end CoulombR12.TreePrices
