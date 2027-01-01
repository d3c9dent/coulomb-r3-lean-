import CoulombR12.Binned.Strong
import CoulombR12.Binned.Threshold

/-! The inverse tree product pays for both thresholds with the adjusted loss. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Binned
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
open SimpleGraph PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

open Reduction
open VelocityTest (name name_ne)
variable {I J J₀ : Full n}
  (caps : 4*w.α < min A.κ (10*A.a))
  (ep : 0 < η)
open VelocityTest (upEdge downEdge imageEdge keptSet)
open Seeds (Compatible graphOf internal)
open FirstEquality (retained part mem_label mem_retained)
open TreeVolume (label Ed)
open Reduction.Blocks (embedEdge embed_inj)
variable {H : Full n} {a₀ : Specification.Route w H} {e₁ e₂ : Sym2 (Fin n)}
    (c : Compatible w F.base A β k hn hc a₀)
    (cut : a₀.cut = none)
    (gr : Seeds.Grown w F.base A β η k (labels hn hc) J (graphOf a₀))



open Flight (adjusted no_gain adjusted_pos)
open VelocityTest (Two)

include tr c cut caps in
theorem earned (hp : 0 < h) (top : Scales.maximum w < h) (l : h ≤ M)
    (m : e₁ ∈ (graphOf a₀).edgeSet)
    (p : (n:ℝ)^M ≤ Graph.sums F.base A (labels hn hc) B.t₁ e₁)
    (two : Two (graphOf a₀) (Graph.sums F.base A (labels hn hc) B.t₁) ((n:ℝ)^h))
    (loss : Reduction.loss n (adjusted F A (labels hn hc)) (graphOf a₀) ≤ δ) :
    Restriction.corrected F.base A a₀.q a₀.F (internal a₀) hn hc ≤
    ENNReal.ofReal ((n:ℝ)^(δ - (M+h))) := by
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have np := zero_lt_one.trans nn
  obtain ⟨j,u,t⟩ := prefer tr c cut (top.trans_le l) m p
  obtain ⟨i,b,z,q⟩ := two.other j
  obtain ⟨k,v,d,y⟩ := alternate tr c cut top b z q
  have p₁ := (Real.rpow_le_rpow_of_exponent_le nn.le
    (show -(4*w.α) ≤ M by linarith [w.ha])).trans t
  have p₂ := (Real.rpow_le_rpow_of_exponent_le nn.le
    (show -(4*w.α) ≤ h by linarith [w.ha])).trans d
  rw [Flight.identity tr c]
  apply ENNReal.ofReal_le_ofReal
  refine VelocityTest.sub_product nn (adjusted_pos tr) (Finset.insert_subset u
    (Finset.singleton_subset_iff.mpr v)) Finset.inter_subset_right ?_ loss
  rw [Real.rpow_add np,Finset.prod_pair y.symm,no_gain tr caps j p₁,no_gain tr caps k p₂]
  exact mul_le_mul t d (by positivity) ((Real.rpow_nonneg np.le _).trans t)

end
end CoulombR12.Binned
