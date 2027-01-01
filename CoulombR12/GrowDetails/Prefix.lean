import CoulombR12.GrowDetails.Chain

/-! Size through any connected exposure, including an unfinished batch. The full k-edge reserve is available. -/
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

/-- A prefix can end while exposing the seed, immediately after a move, or
inside the next move. The middle case counts a completed leaf attachment at once. -/
inductive Prefix (N η α b : ℝ) (w : Sym2 V → ℝ) (g k : ℕ) (I : G.Subgraph) :
    G.Subgraph → Finset (Sym2 V) → Prop where
  | seed {J : G.Subgraph} : J ≤ I → J.Connected → Prefix N η α b w g k I J ∅
  | done {J : G.Subgraph} {E : Finset (Sym2 V)} :
      Ledger N η α b w g k I J E → Prefix N η α b w g k I J E
  | part {A J H : G.Subgraph} {E : Finset (Sym2 V)} :
      Ledger N η α b w g k I A E → Move N η α b w g k A H →
      A ≤ J → J ≤ H → J.Connected → Prefix N η α b w g k I J E

omit [Fintype V] in
lemma count_le (F : Finset (Sym2 V)) (J : G.Subgraph) :
    d J ≤ seedRank29 F J := by
  unfold d seedRank29
  rw [Nat.card_coe_set_eq]
  omega

theorem before (hn : 1 < N) (ha : 0 < α) (hb : 0 < b) (ht : 0 < η) (hk : 1 ≤ k)
    (small : α < 1/10^7*((g:ℝ)+1)^(-4:ℤ)) (stop : Stops F G N w g (lim g k η))
    (seed : Seed N w k I) (a : Prefix N η α b w g k I J E) :
    J.Connected ∧ Holds N η w J E ∧ J.edgeSet.ncard ≤ k+2+(g+1)*k+E.card ∧
    ∃ H : G.Subgraph, Relation.ReflTransGen (Move N η α b w g k) I H ∧ J ≤ H := by
  have prev {A : G.Subgraph} {D} (m : Ledger N η α b w g k I A D) :
      A.Connected ∧ Holds N η w A D ∧ A.edgeSet.ncard ≤ k+2+g*k+D.card := by
    obtain ⟨T,L,t,s,hr,he⟩ := Enlargement.invariant hn ha hb ht small stop seed m.path
    obtain ⟨sz,cost,_⟩ := size_cost s ha small seed.2.2.2 hr he
    have rank := (stop A s.con s.pos sz cost).1
    obtain ⟨c,holds,le⟩ := kept hk seed.1 seed.2.2.1 m
    have q := Nat.mul_le_mul_right k ((count_le F A).trans rank.le)
    exact ⟨c,holds,by omega⟩
  cases a with
  | seed sub c =>
    have h := (Set.ncard_le_ncard (Subgraph.edgeSet_mono sub)).trans seed.2.2.1
    exact ⟨c,empty _ _ _ c,by omega,I,.refl,sub⟩
  | done m =>
    obtain ⟨c,h,z⟩ := prev m
    exact ⟨c,h,by rw [Nat.add_mul,one_mul];omega,J,m.path,le_rfl⟩
  | @part A H _ _ m step sub sub' c =>
    obtain ⟨ca,h,z⟩ := prev m
    have q := (Set.ncard_le_ncard (Subgraph.edgeSet_mono sub')).trans (move_basic hk ca step).2.2
    exact ⟨c,h.mono sub c,by rw [Nat.add_mul,one_mul];omega,_,m.path.tail step,sub'⟩

omit [Fintype V] in
lemma room (ele : E.card ≤ ⌈100/η⌉₊) (g k : ℕ) :
    k+2+(g+1)*k+E.card ≤ lim g k η-k := by
  unfold Reduction.lim
  rw [Nat.le_sub_iff_add_le (by nlinarith)]
  nlinarith

end
end CoulombR12.GrowDetails
