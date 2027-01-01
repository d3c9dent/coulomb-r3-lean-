import CoulombR12.Enlargement.Theorem
import CoulombR3.Section2.DominantCap

/-! A spanning forest pays at most the weight outside it. Positivity is needed only on the specified graph. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.GrowDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {F E : Finset (Sym2 V)}
    {H J I T : G.Subgraph} {w : Sym2 V → ℝ} {N M η α b δ : ℝ} {K R g k r : ℕ}

theorem local_cap {v : Sym2 V → ℝ} (hm : 0 < M)
    (p : ∀ e ∈ J.edgeSet, 0 < w e) (eq : ∀ e ∈ J.edgeSet, w e = v e) :
    capFactor M w J = capFactor M v J := by
  have eq' (x : ℝ) : subgraphAbove w J x = subgraphAbove v J x := by
    refine Subgraph.ext rfl ?_
    funext u z
    apply propext
    change J.Adj u z ∧ x < w s(u,z) ↔ J.Adj u z ∧ x < v s(u,z)
    by_cases h : J.Adj u z
    · rw [eq _ (Subgraph.mem_edgeSet.mpr h)]
    · simp [h]
  have rank : cycleRankAbove w J = cycleRankAbove v J := by
    funext x
    unfold cycleRankAbove
    rw [eq' x]
  rw [capFactor,capFactor,negLogCap_eq_integral M hm w J (fun e he => (p e he).le),
      negLogCap_eq_integral M hm v J (fun e he => (eq _ he) ▸ (p e he).le),rank]

lemma forest (hm : 0 < M) (p : ∀ e ∈ J.edgeSet, 0 < w e)
    (hv : J.verts ⊆ T.verts) (ht : T.coe.IsAcyclic) :
    ∏ e ∈ edges J \ edges T, min 1 (M/w e) ≤ capFactor M w J := by
  let v := fun e => if e ∈ J.edgeSet then w e else 1
  have pos (e) : 0 < v e := by
    unfold v
    split
    · exact p _ ‹_›
    · exact one_pos
  have eq (e) (he : e ∈ J.edgeSet) : w e = v e := by simp [v,he]
  have set_eq : (Set.toFinite (J.edgeSet \ T.edgeSet)).toFinset = edges J \ edges T := by
    ext
    simp [edges]
  have h := forest_cap29 hm v pos J T hv ht
  rw [set_eq] at h
  rw [local_cap hm p eq]
  refine le_trans (le_of_eq ?_) h
  refine Finset.prod_congr rfl fun e he => ?_
  rw [eq _ ((Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp he).1)]

end
end CoulombR12.GrowDetails
