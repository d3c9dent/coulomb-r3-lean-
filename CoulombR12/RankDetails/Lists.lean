import CoulombR12.RankDetails.Blocks

/-! The deficit for both actual large-block lists, including the merged first part. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RankDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {p K R g h d f : ℕ}
set_option synthInstance.maxSize 8192

variable (F : Finset (Sym2 V)) (H : ConnStampedSubgraph G S)
    (C : (blockGraph (H : StampedSubgraph G S)).ConnectedComponent)
    (M : Finset C) (U : Set C) (hU : U = {x | x ∉ M})
    (hMcard : 2 ≤ M.card)
    (hGconn : C.toSimpleGraph.Connected)
    (hnoBridge : ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e)
    (hdeg : ∀ v : C, v ∉ M → C.toSimpleGraph.degree v = 2)
    (hEdge : C.toSimpleGraph.edgeSet.Nonempty)
    (hMsub : blockBasicMarks F H C ⊆ M)
    (g : ℕ) (hg : stampedRank F (H : StampedSubgraph G S) = g)

include hU hMcard hGconn hnoBridge hdeg hEdge hMsub hg

theorem with_exterior (hMax : M.card ≤ max 2 (blockBasicMarks F H C).card)
    (hg5 : 5 ≤ g) (hlarge : g ≤ 5 * blockRank F H.1 C) :
    (∑ i : Option (ChainIndex C.toSimpleGraph U),
        (1-cube g (stampedRank F (largeBlockJ H.1 C M U i)))) < 1 := by
  rw [Fintype.sum_option,largeBlockJ_none_rank F H C M U hU
    (two_le_natCard_of_edgeSet_nonempty C.toSimpleGraph hEdge) hMsub]
  exact block_strict F H C M U hU hMcard hGconn hnoBridge hdeg hEdge hMsub g hg hMax hg5 hlarge

theorem without_exterior (hMax : M.card ≤ max 2 (blockBasicMarks F H C).card)
    (hg5 : 5 ≤ g) (hTop : blockRank F H.1 C = g)
    (i₀ : ChainIndex C.toSimpleGraph U) :
    (∑ i : ChainIndex C.toSimpleGraph U,
        (1-cube g (stampedRank F (largeBlockJEq H.1 C M U i₀ i)))) < 1 := by
  have b := block_strict F H C M U hU hMcard hGconn hnoBridge hdeg hEdge hMsub
    g hg hMax hg5 (by omega)
  have gp : (0:ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have a : cube g g = 1 := by rw [cube,div_self gp.ne',Real.one_rpow]
  rw [hTop,a,sub_self,zero_add] at b
  refine lt_of_eq_of_lt ?_ b
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = i₀
  · subst i
    rw [largeBlockJEq_self_rank F H C M U hU i₀ hMcard hGconn hnoBridge hdeg hEdge
      (hg.trans hTop.symm)]
  · rw [largeBlockJEq_eq_largeBlockJ_of_ne H.1 C M U i₀ i h]

end
end CoulombR12.RankDetails
