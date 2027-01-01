import CoulombR12.Flight.Threshold
import CoulombR12.Flight.Growth

/-! The inverse paid after correction by all internal weak-edge multipliers. -/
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

include h in
lemma adjusted_pos (j : Sym2 (Fin n)) : 0 < adjusted F A (labels hn hc) j :=
  lt_of_lt_of_le
    (show 0 < Graph.values F.base A (labels hn hc) j by
      rw [←Incidence.mass h]; exact h.setup.toSetup.prefix_pos _ _ _ ⟨h.pos.le,le_rfl⟩)
    (along h _).1

include h c in
lemma identity :
    Restriction.corrected F.base A a₀.q a₀.F (internal a₀) hn hc =
    ENNReal.ofReal (∏ j ∈ keptSet a₀, (adjusted F A (labels hn hc) j)⁻¹) := by
  rw [keptSet,←Chords.inside_image,Finset.prod_image (TreeVolume.label_injective _).injOn,
    ENNReal.ofReal_prod_of_nonneg (fun j _ => inv_nonneg.mpr (adjusted_pos h _).le)]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [adjusted,c.dist _ (mem_label a₀.span j)]
  by_cases d : label a₀.q j ∈ a₀.F
  · rw [ite_eq_left d,ite_eq_left (show Volume.tagged a₀.F a₀.q j from d)]
    rfl
  rw [ite_eq_right d,ite_eq_right (show ¬Volume.tagged a₀.F a₀.q j from d)]
  rfl

include h tr c cut gr ep caps in
theorem bill (cn : 0 ≤ χ) (p : w.ζ < χ) :
    Restriction.corrected F.base A a₀.q a₀.F (internal a₀) hn hc ≤
    ENNReal.ofReal ((n:ℝ)^(cost w - χ)) := by
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have y : e ∈ (graphOf a₀).edgeSet := Subgraph.edgeSet_mono gr.done.2.2.1 tr.edge
  obtain ⟨f,m,g⟩ := prefer h c cut p y (tr.heavy.trans (Incidence.physical h _))
  have b := (Real.rpow_le_rpow_of_exponent_le nn.le
    (show -(4*w.α) ≤ χ by linarith [w.ha])).trans g
  rw [identity h c]
  apply ENNReal.ofReal_le_ofReal
  exact VelocityTest.sub_product nn (adjusted_pos h) (Finset.singleton_subset_iff.mpr m)
    Finset.inter_subset_right (by rw [Finset.prod_singleton,no_gain h caps f b];exact g)
    (extended h tr gr caps ep cn)

end
end CoulombR12.Flight
