import CoulombR12.TreePrices.Costs

/-! Three bounds in the original edge variables, uniformly after the choices of fixed parameters. -/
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

theorem paper_exponent {N : ℝ} (h : 1 ≤ N) (C : ℝ) (k r : ℕ) :
    cost C N k r ≤ ENNReal.ofReal C ^ k * ENNReal.ofReal (N^(-Tree.d₀ * r)) :=
  mul_le_mul_right (Tree.relax h (Nat.cast_nonneg r)) _

/-- Proposition p:usecoarse. The exponent in all three conclusions is
5 d₀ per gain. The constant is uniform in the tree, tests, fixed pins,
r and n. The second bound holds at every fixed absolute phase. -/
theorem proposition_usecoarse (F : FlowData a σ) (ad : Admissible W F.toDensity)
    (w : Coordinates.Range) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Graph.Settings, a = A.Tbar → ε ≤ A.ε →
    Initial.fineMark A.ψ →
    ∃ (S : Threshold W (Initial.law F.extended)) (c d D : ℝ) (m M₀ : ℕ)
      (Y : ∀ n, Set (State n)), Parameters F S w A c d D m M₀ Y ∧
    ∀ (Λ : Finset ℝ) (M₁ : ℝ), (∀ x ∈ Λ, 0 < x) → 0 ≤ M₁ →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M K L : ℝ), 0 ≤ K → 0 ≤ L → ∀ᶠ n : ℕ in atTop,
    ∀ {v : ℝ} {H : Full n} {q : Branch H} {α : Orientation q}
      {root : H.verts} {b : Route.Frame H.verts a σ} {E : Set (Config (Ed q))},
    Placed b q root → ∀ t : q.tree.IsTree, Away α root →
    b.B = Window.canonical F.toDensity → 0 ≤ v → v ≤ 1/18 →
    (Tested F S w A Λ c d D m M₁ M K L n α root b (fun _ _ _ _ => True) E →
        ((Measure.pi (ordinaryLaw w F.base A v q)).prod volume) E ≤
          cost C n H.edgeSet.ncard 1) ∧
    (∀ {J : H.coe.Subgraph} {D₀ : Finset (Ed q)}, root ∈ J.verts → Held t J →
      (∀ i : Ed q, i ∈ D₀ ↔ i.val ∈ J.edgeSet) →
      Tested F S w A Λ c d D m M₁ M K L n α root b (Exterior J root) E →
      ∀ (p : Ed q → RoughPin) (z : PhasePoint), sectionCost (ordinaryLaw w F.base A v q) D₀ E p z ≤
        cost C n H.edgeSet.ncard 1) ∧
    (∀ {r : ℕ}, w.β ≤ Fan.β₀/4000 → 0 < r →
      Packed F S w A Λ c d D m M₁ M K L n M₀ r α root b E →
      ((Measure.pi (ordinaryLaw w F.base A v q)).prod volume) E ≤
        cost C n H.edgeSet.ncard r) := by
  obtain ⟨cal,supply⟩ := Calibration.exists_uniform.{0} F.base w.β
  refine ⟨cal.tol,cal.ep,?_⟩
  intro A len eps small
  obtain ⟨S,c,d,D,m,M₀,Y,par⟩ := Integrals.parameters F ad w A small
  refine ⟨S,c,d,D,m,M₀,Y,par,?_⟩
  intro Λ M₁ pos cen
  obtain ⟨C,h⟩ := (thresholds par supply len small eps pos cen).exists
  refine ⟨amount F w A C,lower F w A C,?_⟩
  intro M K L kp lp
  filter_upwards [h M K L kp lp] with n ok v H q α root b E loc t away field lo hi
  refine ⟨full_cost loc t away field lo hi ok,?_,?_⟩
  · intro J D₀ home held area
    exact exterior_cost loc t away home held area field lo hi ok
  · intro r
    exact packed_cost loc t away field lo hi ok

end
end CoulombR12.TreePrices
