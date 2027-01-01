import CoulombR12.Flight.Exclude

/-! The same small physical tree witness serves both launch alternatives. -/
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

structure Tree (F : FlowData a T) (A : Graph.Settings) (l : Sym2 (Fin n) → LocalEdge B)
    (i : Fin n) (χ : ℝ) (J : (⊤ : SimpleGraph (Fin n)).Subgraph) (e : Sym2 (Fin n)) : Prop where
  conn : J.Connected
  ac : J.coe.IsAcyclic
  size : J.edgeSet.ncard ≤ 302
  vertex : i ∈ J.verts
  edge : e ∈ J.edgeSet
  heavy : (n:ℝ)^χ ≤ Graph.values F.base A l e
  others : ∀ k ∈ J.edgeSet, k ≠ e → Marks.marked F.base A.ψ (l k) ∨
    (n:ℝ)^(-2*α₀) ≤ Graph.values F.base A l k

variable (h : Stopped F w A D Z Λ w₀ hn hc x)
include h

theorem single (u : ¬Light B T A i χ) : ∃ J e, Tree F A (labels hn hc) i χ J e := by
  unfold Light at u
  push Not at u
  obtain ⟨j,a,b⟩ := u
  have t : (⊤ : SimpleGraph (Fin n)).Adj i j := a
  let J := (⊤ : SimpleGraph (Fin n)).subgraphOfAdj t
  have q : J.edgeSet = {s(i,j)} := edgeSet_subgraphOfAdj t
  refine ⟨J,s(i,j),Subgraph.subgraphOfAdj_connected t,(IsTree.coe_subgraphOfAdj t).2,?_,
    J.edge_vert (subgraphOfAdj_adj_self t),by simp [q],?_,?_⟩
  · simp [q]
  · have r : bulkWeight B T A.A i j = Graph.values F.base A (labels hn hc) s(i,j) :=
      Graph.reads h.setup.toSetup (B:=F.base) h.first.mem.2 A hn hc i j a
    exact b.le.trans_eq r
  intro k p y
  exact (y (by simpa only [q,mem_singleton_iff] using p)).elim

theorem tracked (u : Monitor.tree (· ≤ ·) F A (labels hn hc) i B.t₁) :
    ∃ J e, Tree F A (labels hn hc) i (1-h₀) J e := by
  obtain ⟨J,c,b,m,s,e,u,k,p⟩ := u
  refine ⟨J,e,c,b,m,s,u,?_,?_⟩
  · rw [h.setup.size,h.setup.toSetup.real_end] at k
    exact k
  intro j a d
  refine (p j a d).imp_right fun y => ?_
  rwa [h.setup.size,h.setup.toSetup.real_end] at y

omit h in
lemma raise (dn : 0 ≤ D₁) (nn : 1 ≤ (n:ℝ))
    (f : Fails F S c₀ d₁ D₁ m₁ x i s (fine n)) :
    Fails F S c₀ d₁ D₁ m₁ x i s (coarse n) := by
  have le : fine n ≤ coarse n := Real.rpow_le_rpow_of_exponent_le nn (by norm_num)
  refine le_trans f (LaunchTest.test_transfer (r:=0) (fun _ _ => (dist_self _).le) ?_
    (by simpa only [mul_zero,zero_add] using le) dn le_rfl (by unfold fine;positivity))
  intro _ e _ g
  rw [mul_zero] at g
  rwa [dist_le_zero.mp g]

end
end CoulombR12.Flight
