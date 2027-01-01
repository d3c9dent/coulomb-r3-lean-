import CoulombR12.Flight.Retained
import CoulombR12.Flight.Cases

/-! A hard incident force always has the retained relative pin, including when growth adds edges. -/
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

include h gr large in
lemma inside (ep' : η ≤ 7/10) (ne : i ≠ j) (p : Primitive.high Primitive.full B T A i j) :
    s(i,j) ∈ (graphOf a₀).edgeSet := by
  by_contra u
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ht := ForceTree.hard h ne p
  rw [Comparison.strongPin,h.setup.size] at ht
  apply gr.done.2.1 ((graphOf a₀) ⊔ (⊤ : SimpleGraph (Fin n)).subgraphOfAdj
    (show (⊤ : SimpleGraph (Fin n)).Adj i j from ne))
  refine .inl ⟨i,gr.done.2.2.1.1 large.vertex,j,ne,u,?_,rfl⟩
  exact (Real.rpow_le_rpow_of_exponent_le nn ep').trans_lt (ht.trans_le (Incidence.physical h _))

include h c cut δ₀ term gr size loss zeta large in
theorem hit (ep' : η ≤ 7/10) :
    e ∈ keptSet a₀ ∧
    ∀ j, i ≠ j → Primitive.high Primitive.full B T A i j → s(i,j) = e := by
  have u := retained h c cut gr δ₀ term size loss zeta large
  refine ⟨u.1,fun j d v => u.2 _ (inside h gr large ep' d v) ?_⟩
  have ht := ForceTree.hard h d v
  rw [Comparison.strongPin,h.setup.size] at ht
  exact ht.le.trans (Incidence.physical h _)

end
end CoulombR12.Flight
