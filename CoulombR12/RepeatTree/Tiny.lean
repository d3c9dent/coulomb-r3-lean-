import CoulombR12.RepeatMeasure.Rate

/-! A heavy edge and two additional links suffice for the strict coarse launch test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatTree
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
open Primitive (full high)
open TreeVolume (Ed label)
variable {u z : Fin n} {C₀ : ℝ} {J : Full n} {l : ℕ} {y₁ r₁ : H.verts}

def Linked (J : Full n) (i : Fin n) (e : Sym2 (Fin n)) (l : ℕ) :=
  ∃ Y : Full n, Y.Connected ∧ Y.coe.IsAcyclic ∧ Y.edgeSet.ncard ≤ l ∧
    i ∈ Y.verts ∧ e ∈ Y.edgeSet ∧ Y.edgeSet ⊆ J.edgeSet

lemma home (edge : s(i,j) ∈ J.edgeSet) : Linked J i s(i,j) 1 := by
  have a : (⊤ : SimpleGraph (Fin n)).Adj i j := J.adj_sub edge
  let Y := (⊤ : SimpleGraph (Fin n)).subgraphOfAdj a
  have q : Y.edgeSet = {s(i,j)} := edgeSet_subgraphOfAdj a
  exact ⟨Y,Subgraph.subgraphOfAdj_connected a,(IsTree.coe_subgraphOfAdj a).2,
    by simp [q],Y.edge_vert (subgraphOfAdj_adj_self a),by simp [q],by rwa [q,singleton_subset_iff]⟩

lemma Linked.more (b : Linked J i e₁ l) (edge : s(i,j) ∈ J.edgeSet) : Linked J j e₁ (l+1) := by
  obtain ⟨Y,c,q,d,m,u,z⟩ := b
  by_cases a : j ∈ Y.verts
  · exact ⟨Y,c,q,by omega,a,u,z⟩
  have adj : (⊤ : SimpleGraph (Fin n)).Adj i j := J.adj_sub edge
  refine ⟨Y ⊔ (⊤ : SimpleGraph (Fin n)).subgraphOfAdj adj,touch_conn29 Y c m adj,
    leaf29 Y ⟨c.coe,q⟩ m a adj,?_,?_,?_,?_⟩
  · rw [touch_edges29]
    exact (Set.ncard_insert_le ..).trans (by omega)
  · rw [touch_verts29 Y m];simp
  · rw [touch_edges29]; exact mem_insert_of_mem _ u
  rw [touch_edges29]
  exact insert_subset edge z

def Floor (F : FlowData a T) (A : Graph.Settings) (hn : 3 ≤ n)
    (hc : B.cls = fun _ => 0) (J : Full n) :=
  ∀ e ∈ J.edgeSet, Marks.marked F.base A.ψ (labels hn hc e) ∨
    (n:ℝ)^(-α₀) ≤ Graph.values F.base A (labels hn hc) e

include tr in
theorem strict (b : Linked J i e₁ l) (small : l ≤ 302)
    (base : Floor F A hn hc J)
    (big : (n:ℝ)^(1-h₀) < Graph.values F.base A (labels hn hc) e₁) :
    Monitor.tree (· < ·) F A (labels hn hc) i B.t₁ := by
  obtain ⟨Y,c,q,d,m,u,z⟩ := b
  refine ⟨Y,c,q,d.trans small,m,_,u,?_,?_⟩
  · change B.N^(1-h₀) < Graph.realMass F.base A _ B.t₁
    rwa [Incidence.mass tr,tr.setup.size]
  intro j y _
  refine (base j (z y)).imp_right fun k => ?_
  change B.N^(-2*α₀) < Graph.realMass F.base A _ B.t₁
  rw [Incidence.mass tr,tr.setup.size]
  exact (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < n by omega))
    (by norm_num [α₀] : -2*α₀ < -α₀)).trans_le k

end
end CoulombR12.RepeatTree
