import CoulombR12.SeedMass.Cost

/-! Both cycle choices give a seed costing at most one hundredth while preserving the tested simple cycle. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.SeedMass
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph Sync Reduction
open Passages Marks Graph
set_option synthInstance.maxSize 8192
variable {V : Type} [Fintype V] {G : SimpleGraph V} {w v : Sym2 V → ℝ}
    {k : ℕ} {N : ℝ} {J : G.Subgraph}

theorem cycle {N a b ε : ℝ} {k kmax : ℕ} {q : Sym2 V → ℝ → ℝ}
    (hn : 1 < N) (ha : 0 < a) (hb : 0 < b)
    (hak : a*k ≤ 1/100) (hk : k ≤ kmax)
    (occ : Test (· ≤ ·) G q w k (N^(-a)) (N^b) ε) :
    ∃ I : G.Subgraph, Seed N w kmax I ∧ loss N w I ≤ 1/100 ∧
      ∃ C, loopSet G C ∧ (↑C : Set _) ⊆ I.edgeSet ∧
        ∃ h : C.Nonempty, ε ≤ cycleSpan q C h * cycleMinWeight w C h := by
  have np := zero_lt_one.trans hn
  have build (J : G.Subgraph) (c : J.Connected) (sz : J.edgeSet.ncard ≤ k)
      (lo : ∀ e ∈ J.edgeSet, N^(-a) ≤ w e) : Seed N w kmax J ∧ loss N w J ≤ 1/100 :=
    ⟨⟨c,fun e h => (Real.rpow_pos_of_pos np _).trans_le (lo e h),by omega,
      cycle_loss hn ha.le hak sz lo⟩,many hn ha.le sz lo hak⟩
  obtain ⟨C,loop,ne,span,h⟩ := occ
  rcases h with ⟨sz,large⟩|⟨H,c,sz,_,sub,lo⟩
  · obtain ⟨x,p,cyc,rfl⟩ := loop
    have eq : (↑p.edges.toFinset : Set _) = p.toSubgraph.edgeSet := by
      ext; simp [Walk.edgeSet]
    have bound : p.toSubgraph.edgeSet.ncard ≤ k := by
      rw [← eq,Set.ncard_coe_finset]
      exact sz
    have high (e) (he : e ∈ p.toSubgraph.edgeSet) : N^(-a) ≤ w e :=
      (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith : -a ≤ b)).trans (large e (eq.ge he))
    obtain ⟨seed,cost⟩ := build _ p.toSubgraph_connected bound high
    exact ⟨p.toSubgraph,seed,cost,_,⟨x,p,cyc,rfl⟩,eq.le,ne,span⟩
  · exact ⟨H,(build H c sz lo).1,(build H c sz lo).2,C,loop,sub,ne,span⟩

end
end CoulombR12.SeedMass
