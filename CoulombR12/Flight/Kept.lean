import CoulombR12.Flight.Threshold

/-! The retained internal edges form a genuine tree on the original labels. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Flight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open CoulombR3.Section3.Stop (Decay)
open Comparison (region bound)
open LaunchTest (actual ordinary fine coarse test)
variable {z : PhasePoint} {X₀ : Set (State n)}
    {x₁ : X} {K : Set PhasePoint}
open Restoration (R Rp)
variable {p : ℝ} {E : Set PhasePoint} {x₀ : PhasePoint}
open SimpleGraph
variable {J : (⊤ : SimpleGraph (Fin n)).Subgraph} {e : Sym2 (Fin n)}
  {l : Sym2 (Fin n) → LocalEdge B}
open Reduction
variable {I I₀ J₀ : Full n} {η : ℝ}
    (h : Stopped F w A D Z Λ w₀ hn hc x)
    (tr : Tree F A (labels hn hc) i χ J e)
variable {f : Sym2 (Fin n) → ℝ}
  (q : Seeds.Grown w F.base A β η k (labels hn hc) J J₀)
  (caps : 4*w.α < min A.κ (10*A.a))
  (ep : 0 < η)
open VelocityTest (upEdge downEdge imageEdge keptSet)
open Seeds (Compatible graphOf internal)
open FirstEquality (retained part mem_label mem_retained)
open TreeVolume (label Ed)
open Reduction.Blocks (embedEdge embed_inj)
variable {H : Full n} {a₀ : Specification.Route w H} {e₂ : Sym2 (Fin n)}
    (c : Compatible w F.base A β k hn hc a₀)
    (cut : a₀.cut = none)
    (gr : Seeds.Grown w F.base A β η k (labels hn hc) J (graphOf a₀))

open Specification (twig)

lemma kept_tree (a₀ : Specification.Route w H) :
    ∃ R : Full n, R.Connected ∧ R.coe.IsAcyclic ∧ Reduction.edges R = keptSet a₀ := by
  let σ : a₀.J.verts → Fin n := fun x => x.val.val
  have inj : Injective σ := Subtype.val_injective.comp Subtype.val_injective
  let D := Stop.placed (twig a₀.q a₀.J) inj
  have p := Stop.placed_tree inj a₀.twigs
  refine ⟨D,p.1,p.2,?_⟩
  ext j
  rw [Reduction.edges,Set.Finite.mem_toFinset,show D = Stop.placed (twig a₀.q a₀.J) inj from rfl,Stop.placed_set]
  constructor
  · rintro ⟨e,u,rfl⟩
    have g : Sym2.map σ e = imageEdge a₀ e := by
      induction e using Sym2.ind with
      | _ v w => rfl
    rw [g]
    exact downEdge u
  intro m
  obtain ⟨r,s⟩ := Finset.mem_inter.mp m
  obtain ⟨e,u,rfl⟩ := upEdge (a:=a₀) ((Set.Finite.mem_toFinset _).mp s)
  refine ⟨e,?_,?_⟩
  · obtain ⟨f,q,g⟩ := Finset.mem_image.mp r
    have a : f = embedEdge a₀.J e := embed_inj H g
    have b : embedEdge a₀.J e ∈ a₀.q.tree.edgeSet := a ▸ SimpleGraph.mem_edgeFinset.mp q
    induction e using Sym2.ind with
    | _ i j => exact (show (twig a₀.q a₀.J).Adj i j from ⟨u,b⟩)
  induction e using Sym2.ind with
  | _ v w => rfl

theorem upper_tree (a₀ : Specification.Route w H) (bound : Stop.Trees f m C)
    (r : (graphOf a₀).edgeSet.ncard ≤ m) :
    ∏ j ∈ keptSet a₀, f j ≤ C := by
  obtain ⟨R,u,v,a⟩ := kept_tree a₀
  have z : R.edgeSet.ncard ≤ m := by
    rw [←Reduction.card_edges,a]
    exact (Finset.card_le_card (show keptSet a₀ ⊆ Reduction.edges (graphOf a₀)
      from Finset.inter_subset_right)).trans ((Reduction.card_edges _).le.trans r)
  rw [←a]
  exact bound R u v z

end
end CoulombR12.Flight
