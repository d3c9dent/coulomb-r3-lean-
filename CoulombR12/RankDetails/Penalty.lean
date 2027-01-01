import CoulombR3.Section2.RankCore

/-! The square penalty identity on the actual stamped partitions, with an explicit lower bound. -/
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

theorem penalty
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ConnStampedSubgraph G S) (J : ι → ConnStampedSubgraph G S)
    (X : ι → Set (Sym2 V)) (p : ℕ) (hp : 1 ≤ p)
    (hcard : Fintype.card ι = p + 1)
    (hJedge : ∀ i, (J i : StampedSubgraph G S).sub.edgeSet =
        (H : StampedSubgraph G S).sub.edgeSet \ X i)
    (hXsub : ∀ i, X i ⊆ (H : StampedSubgraph G S).sub.edgeSet)
    (hXdisj : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hXcover : Set.iUnion X = (H : StampedSubgraph G S).sub.edgeSet)
    (hpos : ∀ i, 1 ≤ edgeCount (J i : StampedSubgraph G S)) :
    let k := (edgeCount (H : StampedSubgraph G S) : ℝ)
    let kᵢ := fun i => (edgeCount (J i : StampedSubgraph G S) : ℝ)
    let x := fun i => ((X i).ncard : ℝ)
    p*k^2 - (∑ i, kᵢ i^2) = ∑ i, x i * kᵢ i ∧
    k ≤ ∑ i, x i * kᵢ i ∧ k = (p:ℝ)⁻¹ * ∑ i, kᵢ i := by
  intro k kᵢ x
  have p₀ : 0 < (p:ℝ) := by exact_mod_cast hp
  have m : ∑ i, kᵢ i = p*k :=
    sum_edgeCount_eq_of_partition H J X p hcard hJedge hXsub hXdisj hXcover hpos
  have e (i : ι) : kᵢ i + x i = k := by
    have l := Set.ncard_le_ncard (hXsub i)
    dsimp only [kᵢ,x,k,edgeCount]
    rw [hJedge,Set.ncard_sdiff (hXsub i),Nat.cast_sub l,sub_add_cancel]
  have u : ∑ i, x i = k := by
    have z : (∑ i, (kᵢ i+x i)) = ∑ _ : ι, k := Finset.sum_congr rfl (fun i _ => e i)
    rw [Finset.sum_add_distrib,m,Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one] at z
    linarith
  refine ⟨?_,?_,by rw [m,inv_mul_cancel_left₀ p₀.ne']⟩
  · rw [sub_eq_iff_eq_add,←Finset.sum_add_distrib,show ↑p*k^2 = k*(↑p*k) by ring,←m,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    linarith only [congrArg (fun t => t*kᵢ i) (e i)]
  · refine u.ge.trans ?_
    exact Finset.sum_le_sum fun i _ => le_mul_of_one_le_right
      (by unfold x;positivity) (by unfold kᵢ;exact_mod_cast hpos i)

end
end CoulombR12.RankDetails
