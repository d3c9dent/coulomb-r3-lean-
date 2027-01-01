import CoulombR12.RankDetails.Chains

/-! Exact deficit on the chain deletion indices constructed in the graph proof. -/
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

theorem block_sum :
    (1-cube g (blockRank F H.1 C)) +
      (∑ i : ChainIndex C.toSimpleGraph U,
        (1-cube g (stampedRank F (largeBlockJ H.1 C M U (some i))))) =
      loss g (blockRank F H.1 C) (Nat.card (ChainIndex C.toSimpleGraph U))
        (blockDistinguished F H.1 C) := by
  unfold loss
  rw [add_assoc (1-cube _ _),←distinguishedChainFinset_card F H C M U hU hMsub]
  congr 1
  apply split_sum
  intro i
  rw [largeBlockJ_chain_rank_group F H C M U hU i hMcard hGconn hnoBridge hdeg hEdge hMsub g hg]
  split <;> rfl

theorem block_strict (hMax : M.card ≤ max 2 (blockBasicMarks F H C).card)
    (hg5 : 5 ≤ g) (hlarge : g ≤ 5 * blockRank F H.1 C) :
    (1-cube g (blockRank F H.1 C)) +
      (∑ i : ChainIndex C.toSimpleGraph U,
        (1-cube g (stampedRank F (largeBlockJ H.1 C M U (some i))))) < 1 := by
  have hh := (blockRank_le_stampedRank F H C).trans hg.le
  have hpos : 0 < blockRank F H.1 C := by omega
  obtain ⟨hd,hf,hdf⟩ := chain_count_parameters F H g hg C M U hU hMsub hMcard
    hMax hGconn hdeg hEdge hpos hg5
  obtain ⟨a,b,c⟩ := chain_loss hg5 hh hlarge hd hf hdf
  rw [block_sum F H C M U hU hMcard hGconn hnoBridge hdeg hEdge hMsub g hg]
  exact a.trans_le (b.trans c)

end
end CoulombR12.RankDetails
