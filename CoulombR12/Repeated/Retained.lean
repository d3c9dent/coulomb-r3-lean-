import CoulombR12.Repeated.Product

/-! One heavy physical edge pays for the tree and controls all other incident weights. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Repeated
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
open VelocityTest (name name_ne logOK keptSet)
open Seeds (Compatible graphOf internal)
variable {I₀ J₀ H : Full n} {a₀ : Specification.Route w H}
    {e₁ e₂ : Sym2 (Fin n)}
    (caps : 4*w.α < min A.κ (10*A.a))
    (ep : 0 < η)

variable (c : Compatible w F.base A β k hn hc a₀)
    (cut : a₀.cut = none)
    (gr : Seeds.Grown w F.base A β η k (labels hn hc) I₀ (graphOf a₀))
    (δ₀ : w.δ' ≤ w.p.deltaStar) (term : Graph.Terminal w D Z n)
    (size : Pruning.SmallTrees w D Z (lim w.g k η) n)
    (debt : Reduction.loss n (Flight.adjusted F A (labels hn hc)) (graphOf a₀) ≤ δ)
    (edge : e₁ ∈ (graphOf a₀).edgeSet)
    (heavy : (n:ℝ)^χ ≤ Graph.sums F.base A (labels hn hc) B.t₁ e₁)

include tr c cut gr δ₀ term size debt edge heavy in
theorem retained (l : Scales.maximum w < M) (h : M ≤ χ) (room : 1+w.δ'+δ < χ+M) :
    e₁ ∈ keptSet a₀ ∧ ∀ j ∈ (graphOf a₀).edgeSet,
      (n:ℝ)^M ≤ Graph.sums F.base A (labels hn hc) B.t₁ j → j = e₁ := by
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  obtain ⟨j,m,a⟩ := Binned.prefer tr c cut (l.trans_le h) edge heavy
  have same (r : Sym2 (Fin n)) (z : r ∈ (graphOf a₀).edgeSet)
      (p : (n:ℝ)^M ≤ Graph.sums F.base A (labels hn hc) B.t₁ r) : r = j := by
    by_contra ne
    obtain ⟨f,b,u,d⟩ := Binned.alternate tr c cut l z ne p
    exact d (separate nn (fun _ => tr.setup.toSetup.total_pos F.base A _ ⟨tr.pos.le,le_rfl⟩)
      (size tr.setup.toSetup tr.pos (tr.endpoint δ₀ term).1) gr.done.2.2.2.2.1
      ((loss tr _).trans debt) m b a u room).symm
  have eq := same _ edge ((Real.rpow_le_rpow_of_exponent_le nn.le h).trans heavy)
  exact ⟨eq.symm ▸ m,fun j y k => (same j y k).trans eq.symm⟩

include tr gr in
theorem incident (y : i ∈ (graphOf a₀).verts) (ne : i ≠ j) (z : s(i,j) ≠ e₁)
    (m : η ≤ M)
    (small : ∀ p ∈ (graphOf a₀).edgeSet,
      (n:ℝ)^M ≤ Graph.sums F.base A (labels hn hc) B.t₁ p → p = e₁) :
    bulkWeight B T A.A i j ≤ (n:ℝ)^M := by
  change bulkWeight B F.base.T A.A i j ≤ _
  rw [Graph.reads tr.setup.toSetup (B:=F.base) tr.first.mem.2 A hn hc i j ne]
  refine (Incidence.physical tr _).trans ?_
  by_cases a : s(i,j) ∈ (graphOf a₀).edgeSet
  · exact le_of_not_ge (fun u => z (small _ a u))
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by
    exact_mod_cast (show 1 ≤ n by omega) : 1 ≤ (n:ℝ)) m)
  by_contra! p
  have b : (⊤ : SimpleGraph (Fin n)).Adj i j := ne
  exact gr.done.2.1 _ (.inl ⟨i,y,j,b,a,p,rfl⟩)

include tr c debt in
theorem single (m : e₁ ∈ keptSet a₀)
    (physical : (n:ℝ)^χ ≤ Graph.values F.base A (labels hn hc) e₁) :
    Restriction.corrected F.base A a₀.q a₀.F (internal a₀) hn hc ≤
    ENNReal.ofReal ((n:ℝ)^(δ - χ)) := by
  rw [Flight.identity tr c]
  apply ENNReal.ofReal_le_ofReal
  refine VelocityTest.sub_product (by exact_mod_cast (show 1 < n by omega))
    (Flight.adjusted_pos tr) (Finset.singleton_subset_iff.mpr m) Finset.inter_subset_right ?_ debt
  rw [Finset.prod_singleton]
  exact physical.trans (Flight.along tr _).1

end
end CoulombR12.Repeated
