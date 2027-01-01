import CoulombR12.Flight.One
import CoulombR12.Flight.Bill

/-! Any hard edge of the grown seed is the distinguished edge and is retained. -/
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
variable (δ₀ : w.δ' ≤ w.p.deltaStar) (term : Graph.Terminal w D Z n)
    (size : Pruning.SmallTrees w D Z (lim w.g k η) n)
    (loss : cost w ≤ 1/10)
    (zeta : w.ζ < 7/10)
    (large : Tree F A (labels hn hc) i (1-h₀) J e)

include h δ₀ term gr size loss large in
theorem unique {j r : Sym2 (Fin n)} (u : j ∈ keptSet a₀) (v : r ∈ keptSet a₀)
    (a : (n:ℝ)^(7/10:ℝ) ≤ Graph.sums F.base A (labels hn hc) B.t₁ j)
    (b : (n:ℝ)^(7/10:ℝ) ≤ Graph.sums F.base A (labels hn hc) B.t₁ r) :
    j = r := by
  have p := (h.endpoint δ₀ term).1
  have price := gr.done.2.2.2.2.2.trans (add_le_add_left
    (loss_bound h large (by norm_num [h₀])) _)
  exact at_most_one (by exact_mod_cast (show 1 < n by omega))
    (fun _ => h.setup.toSetup.total_pos F.base A _ ⟨h.pos.le,le_rfl⟩)
    (size h.setup.toSetup h.pos p) gr.done.2.2.2.2.1 (price.trans loss) u v a b

include h c cut δ₀ term gr size loss zeta large in
theorem retained :
    e ∈ keptSet a₀ ∧ ∀ j ∈ (graphOf a₀).edgeSet,
      (n:ℝ)^(7/10:ℝ) ≤ Graph.sums F.base A (labels hn hc) B.t₁ j → j = e := by
  have y : e ∈ (graphOf a₀).edgeSet := Subgraph.edgeSet_mono gr.done.2.2.1 large.edge
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have g := (Real.rpow_le_rpow_of_exponent_le nn
    (show (7:ℝ)/10 ≤ 1-h₀ by norm_num [h₀])).trans
    (large.heavy.trans (Incidence.physical h _))
  obtain ⟨j,m,a⟩ := prefer h c cut zeta y g
  have same (r : Sym2 (Fin n)) (l : r ∈ (graphOf a₀).edgeSet)
      (p : (n:ℝ)^(7/10:ℝ) ≤ Graph.sums F.base A (labels hn hc) B.t₁ r) : r = j := by
    by_contra ne
    obtain ⟨f,b,u,d⟩ := alternate h c cut zeta l ne p
    exact d (unique h gr δ₀ term size loss large b m u a)
  have eq := same _ y g
  exact ⟨eq.symm ▸ m,fun j y k => (same j y k).trans eq.symm⟩

end
end CoulombR12.Flight
