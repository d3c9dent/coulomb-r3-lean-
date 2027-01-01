import CoulombR12.ExteriorDetails.Indices

/-! The rank increment, product identity for the cycle cap, and the variation bound with coefficient eighteen. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ExteriorDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 CoulombR3.Section3 Exterior
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m k R n j l : ℕ}
    {M c B L ε N α η σ δ T C : ℝ} {H D : StampedSubgraph G (Fin m)}
    {F : Finset (Sym2 V)} {w : Sym2 V → ℝ}

/-- Recover both extension conditions at once. The cap uses only the
edge bound on the common vertices. The overlap term is the R12 constant. -/
theorem extension (hw : ∀ e, 0 ≤ w e) (hm : 0 < M)
    (ch : H.sub.Connected) (cd : D.sub.Connected)
    (dis : Disjoint H.sub.edgeSet D.sub.edgeSet)
    (meet : (H.sub.verts ∩ D.sub.verts).Nonempty)
    (low : ∀ u v, u ∈ H.sub.verts → D.sub.Adj u v → w s(u,v) ≤ M)
    (rank : exteriorRank F (H.sub ⊔ D.sub) = exteriorRank F H.sub + j)
    (budget : j ≤ R) (hd : stampVariation D ≤ C) :
    j = exteriorRank F D.sub+(H.sub.verts ∩ D.sub.verts).ncard-1 ∧
    (H.sub.verts ∩ D.sub.verts).ncard ≤ R+1 ∧
    capFactor M w (H.sub ⊔ D.sub) = capFactor M w H.sub * capFactor M w D.sub ∧
    stampVariation (graft H D) ≤ stampVariation H + (C+18*((R:ℝ)+1)) := by
  have eq := exterior_rank_union F _ _ ch cd dis meet
  have e : j = exteriorRank F D.sub+(H.sub.verts ∩ D.sub.verts).ncard-1 := by omega
  have ov : (H.sub.verts ∩ D.sub.verts).ncard ≤ R+1 := by omega
  refine ⟨e,ov,exterior_cap w hw hm _ _ dis low,?_⟩
  have card : (Set.toFinite (H.sub.verts ∩ D.sub.verts)).toFinset.card ≤ R+1 := by
    rw [←Set.ncard_eq_toFinset_card]
    exact ov
  obtain ⟨_,_,_,_,_,_,z⟩ := StampJoin.lemma_join (graft_left _ _) (graft_right _ _ dis)
    (graft_data _ _ dis).1 (graft_data _ _ dis).2 card
  push_cast at z
  linarith [(abs_le.mp z).2]

end
end CoulombR12.ExteriorDetails
