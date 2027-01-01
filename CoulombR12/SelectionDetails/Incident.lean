import CoulombR12.SelectionDetails.Change
import CoulombR12.StampJoin.Sharp

/-! All three steps in the one-edge price estimate, applying the 18d join lemma with C = 10000. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SelectionDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m K R n q : ℕ}
  {N δ α ε c B L : ℝ}
local notation "Graph" => ConnStampedSubgraph G (Fin m)

lemma variation_add (X : StampedSubgraph G (Fin m)) {u v : V} (h : G.Adj u v)
    (hn : s(u,v) ∉ X.sub.edgeSet) (l : Fin m) :
    stampVariation (X.addEdge u v h l) ≤ stampVariation X + 38 := by
  let Y : StampedSubgraph G (Fin m) :=
    ⟨G.subgraphOfAdj h,fun e => if e = s(u,v) then some l else none,by
      intro e; rw [SimpleGraph.edgeSet_subgraphOfAdj]; split <;> simp_all⟩
  have ey : CoulombR3.Section2.edgeFinset Y = {s(u,v)} := by ext; simp [Y]
  have le : Y ≤ X.addEdge u v h l := by
    refine ⟨le_sup_right,?_⟩
    intro e he
    have : e = s(u,v) := by
      have a := (Y.stamp_support e).mp he
      simpa [Y] using a
    subst e
    simp [Y,StampedSubgraph.addEdge]
  have hd : Disjoint (CoulombR3.Section2.edgeFinset X) (CoulombR3.Section2.edgeFinset Y) := by simp [ey,hn]
  have un : CoulombR3.Section2.edgeFinset (X.addEdge u v h l) = CoulombR3.Section2.edgeFinset X ∪ CoulombR3.Section2.edgeFinset Y := by
    rw [touch_edges_fin29,ey]; ext; simp
  have size : (Set.toFinite (X.sub.verts ∩ Y.sub.verts)).toFinset.card ≤ 2 := by
    have sub : (Set.toFinite (X.sub.verts ∩ Y.sub.verts)).toFinset ⊆ ({u,v} : Finset V) := by
      intro a ha
      simpa [Y] using ((Set.Finite.mem_toFinset _).mp ha).2
    exact (Finset.card_le_card sub).trans (by
      by_cases e : u=v <;> simp [e])
  obtain ⟨_,_,_,_,_,_,b⟩ := StampJoin.lemma_join (d:=2) (X.le_addEdge u v h l hn) le hd un size
  have a := stampVariation_le_two_mul_edgeCount Y
  have e : edgeCount Y = 1 := by simp [Y,edgeCount]
  rw [e] at a
  norm_num at a b
  linarith [le_abs_self (stampVariation (X.addEdge u v h l) - stampVariation X - stampVariation Y)]

theorem incident_price (hc : 0 < c) (hb : 1 ≤ B) (hl : 0 < L)
    (hcl : 1 ≤ c*L) (hbl : 20000 ≤ ε*B) (hl' : 402 ≤ ε*c*L)
    (X : StampedSubgraph G (Fin m)) (hs : graphSizeD c B L X ≤ 100)
    {u v : V} (h : G.Adj u v) (hn : s(u,v) ∉ X.sub.edgeSet) (l : Fin m) :
    penaltyS c B L (X.addEdge u v h l) - penaltyS c B L X ≤
      (2*(edgeCount X:ℝ)+1)/(c^2*L) + 10000*L/B ∧
    (2*(edgeCount X:ℝ)+1)/(c^2*L) + 10000*L/B ≤ 201/c + 10000*L/B ∧
    201/c + 10000*L/B ≤ ε*L := by
  have bp : 0 < B := by linarith
  obtain ⟨a,b⟩ := max_le_iff.mp hs
  rw [div_le_iff₀ (by positivity)] at a b
  have e : edgeCount (X.addEdge u v h l) = edgeCount X + 1 := by
    rw [edgeCount,StampedSubgraph.addEdge,touch_edges29,Set.ncard_insert_of_notMem hn]
    rfl
  have z := pow_le_pow_left₀ (stampVariation_nonneg _) (variation_add X h hn l) 2
  have q : L*stampVariation (X.addEdge u v h l)^2/B^2 - L*stampVariation X^2/B^2 ≤ 10000*L/B := by
    rw [←sub_div,div_le_iff₀ (by positivity),show 10000*L/B*B^2 = 10000*L*B by field_simp]
    have zz : stampVariation (X.addEdge u v h l)^2 - stampVariation X^2 ≤ 10000*B := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left zz hl.le]
  refine ⟨?_,?_,?_⟩
  · rw [penaltyS,penaltyS,e,Nat.cast_add,Nat.cast_one,add_sub_add_comm,←sub_div]
    rw [show ((edgeCount X:ℝ)+1)^2 - edgeCount X^2 = 2*(edgeCount X:ℝ)+1 by ring]
    exact add_le_add le_rfl q
  · apply add_le_add_left
    rw [div_le_iff₀ (by positivity),show 201/c*(c^2*L) = 201*c*L by field_simp]
    linarith
  · have u : 201/c ≤ ε*L/2 := (div_le_iff₀ hc).mpr (by linarith)
    have v : 10000*L/B ≤ ε*L/2 := (div_le_iff₀ bp).mpr
      (by linarith only [mul_le_mul_of_nonneg_right hbl hl.le])
    linarith

end
end CoulombR12.SelectionDetails
