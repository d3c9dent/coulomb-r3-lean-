import CoulombR12.Flight.Kept

/-! The retained internal tree can carry at most one weight above the hard threshold. -/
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

theorem at_most_one (nn : 1 < (n:ℝ)) (p : ∀ j, 0 < f j)
    (u : Stop.Trees f m ((n:ℝ)^(1+w.δ'))) (r : (graphOf a₀).edgeSet.ncard ≤ m)
    (paid : Reduction.loss n f (graphOf a₀) ≤ 1/10)
    (e₁ : e ∈ keptSet a₀) (q : e₂ ∈ keptSet a₀)
    (y : (n:ℝ)^(7/10:ℝ) ≤ f e) (b : (n:ℝ)^(7/10:ℝ) ≤ f e₂) :
    e = e₂ := by
  by_contra z
  have np := zero_lt_one.trans nn
  have y₂ : (n:ℝ)^((7:ℝ)/10+7/10) ≤ ∏ j ∈ ({e,e₂} : Finset _), f j := by
    rw [Real.rpow_add np,Finset.prod_insert (by simpa using z),Finset.prod_singleton]
    exact mul_le_mul y b (by positivity) (p _).le
  have sub : ({e,e₂} : Finset _) ⊆ keptSet a₀ :=
    Finset.insert_subset e₁ (Finset.singleton_subset_iff.mpr q)
  have a := VelocityTest.sub_product nn p sub Finset.inter_subset_right y₂ paid
  rw [Finset.prod_inv_distrib] at a
  have d := inv_anti₀ (Finset.prod_pos fun j _ => p j) (upper_tree a₀ u r)
  rw [←Real.rpow_neg np.le] at d
  exact (Real.rpow_lt_rpow_of_exponent_lt nn
    (show 1/10-((7:ℝ)/10+7/10) < -(1+w.δ') by linarith [w.hu])).not_ge (d.trans a)

end
end CoulombR12.Flight
