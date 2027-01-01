import CoulombR12.TreePrices.Threshold

/-! Transfer the ordinary densities to free vertices. The extra variable at the root has mass one. -/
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

variable (fees : OrdinaryFees w F.base A n)
    (len : a = A.Tbar) (large : extent w F.base ≤ ForceTree.window F C)
include fees lo hi in
lemma control (j : Ed q₀) :
    TreeVolume.Control A.Tbar F.base.T (extent w F.base) (ceiling w F.base A)
      (constant w F.base A * Real.log n ^ 3) (ordinaryLaw w F.base A v q₀ j) :=
  fees.control q₀ lo hi j

include fees lo hi in
lemma ordinary_finite (j : Ed q₀) : IsFiniteMeasure (ordinaryLaw w F.base A v q₀ j) :=
  (control lo hi fees j).fin

include fees lo hi tree in
lemma vertex_mass (x : H.verts) :
    assign tree root (ordinaryLaw w F.base A v q₀) x univ ≤ ENNReal.ofReal (ceiling w F.base A) := by
  rw [assign]; split
  · exact (control lo hi fees _).mass
  rw [measure_univ]
  exact ENNReal.one_le_ofReal.mpr (le_max_left ..)

include fees lo hi tree in
lemma vertex_finite (x : H.verts) :
    IsFiniteMeasure (assign tree root (ordinaryLaw w F.base A v q₀) x) :=
  ⟨(vertex_mass tree lo hi fees x).trans_lt ENNReal.ofReal_lt_top⟩

include fees lo hi tree loc large len in
theorem reference (J₂ : SimpleGraph H.verts) :
    ∃ μ : H.verts → Measure R3, (∀ i, IsProbabilityMeasure (μ i)) ∧
      Integrals.Laws B₁ J₂ (fun _ => True) C (constant w F.base A) 3 F n
        (assign tree root (ordinaryLaw w F.base A v q₀)) μ := by
  let ν := assign tree root (ordinaryLaw w F.base A v q₀)
  have ctrl (x : H.verts) (hx : 0 < B₁.G.dist B₁.root x) :
      TreeVolume.Control a σ (ForceTree.window F C) (ceiling w F.base A)
        (constant w F.base A * Real.log n ^ 3) (ν x) := by
    have ne : x ≠ root := by rintro rfl; rw [loc.start,SimpleGraph.dist_self] at hx; omega
    conv => arg 1; rw [len]
    rw [show ν x =
      ordinaryLaw w F.base A v q₀ (incoming tree root ⟨x,ne⟩) by simp [ν,assign,ne]]
    exact (control lo hi fees _).weaken ((Volume.extent_pos ..).trans_le large) large le_rfl le_rfl
  have pick (x : H.verts) : ∃ μ : Measure R3, IsProbabilityMeasure μ ∧
      (0 < B₁.G.dist B₁.root x → ν x ≤ CoulombR12.Route.major (constant w F.base A) 3 n •
        FreePin.ref a σ (ForceTree.window F C) μ) := by
    by_cases h : 0 < B₁.G.dist B₁.root x
    · obtain ⟨μ,m,b⟩ := (ctrl x h).dom
      refine ⟨μ,m,fun _ => ?_⟩
      norm_num [CoulombR12.Route.major]
      exact b
    exact ⟨Measure.dirac 0,inferInstance,fun y => (h y).elim⟩
  choose μ m b using pick
  exact ⟨μ,m,fun x _ p => ⟨b x p,fun _ _ => (ctrl x p).symm.interior _ _⟩⟩


end
end CoulombR12.TreePrices
