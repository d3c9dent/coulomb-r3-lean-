import CoulombR12.PieceDetails.Codes

/-! The geometric bound under the actual rank-control thresholds, uniformly in the graph and stamp set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PieceDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph

variable {V : Type*} {A B C D : Finset (Sym2 V)} {r x y : V} {g : ℕ}

variable [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "Graph" => ConnStampedSubgraph G (Fin m)

theorem series (F : Finset (Sym2 V)) (g : ℕ) (hg : 0 < g)
    (s : Finset Graph) (hs : ∀ X ∈ s, X.1.sub.coe.IsAcyclic)
    (W : Graph → ℝ) (hw : ∀ X, 0 ≤ W X)
    {N δ : ℝ} (hd : 0 < δ) (hn : 1 ≤ N)
    (lo : ∀ j < g, rankSum F W j ≤ N^(1+δ))
    (hi : ∀ j, g ≤ j → j ≤ 2*g → rankSum F W j ≤ N^(-30:ℝ))
    (small : ((g:ℝ)+1)*N^(-30:ℝ) ≤ 1/2) :
    ∃ L : Graph → List Graph, (∀ X ∈ s, Decomp X (L X)) ∧
      (∑ X ∈ s, ((L X).map W).prod) ≤ 2*(g+1:ℝ)*N^(1+δ) := by
  obtain ⟨hy,hx,ht⟩ := two_windows F W hw g hn lo hi small
  obtain ⟨L,h,hl⟩ := list_bound F g hg s hs W hw hy
  refine ⟨L,h,hl.trans (hx.trans (ht.trans ?_))⟩
  linarith only [Real.one_le_rpow hn (show 0 ≤ 1+δ by linarith)]

theorem from_thresholds {K : ℕ} (hk : 10 ≤ K) {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/10) :
    let r := firstRank (K:=K) (by omega) δ (-64)
    let g := firstRank (K:=K) (by omega) δ (-30)
    ∀ᶠ N : ℝ in atTop,
      ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {m : ℕ} (F : Finset (Sym2 V))
        (W : ConnStampedSubgraph G (Fin m) → ℝ), (∀ X, 0 ≤ W X) →
        (∀ j ≤ r, rankSum F W j ≤ N ^ rankThreshold K δ j) →
        ∀ s : Finset (ConnStampedSubgraph G (Fin m)), (∀ X ∈ s, X.1.sub.coe.IsAcyclic) →
        ∃ L : ConnStampedSubgraph G (Fin m) → List (ConnStampedSubgraph G (Fin m)),
          (∀ X ∈ s, Decomp X (L X)) ∧ (∑ X ∈ s, ((L X).map W).prod) ≤
            2*(g+1:ℝ)*N^(1+δ) := by
  intro r g
  obtain ⟨hkg,_,hgr⟩ : K < g ∧ 100 ≤ r ∧ 4*g ≤ r := rank_range29 hk hd hu
  have anti : StrictAnti (rankThreshold K δ) := strictAnti_nat_of_succ_lt
    fun j => sub_pos.mp (rank_step29 hk hd hu j).1
  have ht : rankThreshold K δ g ≤ -30 := (first_spec _ _ _).1
  have hz : rankThreshold K δ 0 = 1+δ := by simp [rankThreshold]
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop (2*((g:ℝ)+1))] with N hn nb
  intro V _ G m F W hw h s hs
  refine series F g (by omega) s hs W hw hd hn.le ?_ ?_ ?_
  · intro j hj
    exact (h j (by omega)).trans (Real.rpow_le_rpow_of_exponent_le hn.le
      ((anti.antitone (Nat.zero_le j)).trans hz.le))
  · intro j hj jr
    exact (h j (by omega)).trans (Real.rpow_le_rpow_of_exponent_le hn.le
      ((anti.antitone hj).trans ht))
  · refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn.le
      (show (-30:ℝ) ≤ -1 by norm_num)) (by positivity : 0 ≤ (g:ℝ)+1)).trans ?_
    rw [Real.rpow_neg_one,←div_eq_mul_inv,div_le_iff₀ (by linarith : 0 < N)]
    linarith

end
end CoulombR12.PieceDetails
