import CoulombR12.PieceDetails.Penalized

/-! Arm estimate from the ordered-list bound and the depth-two stamp fibers of Section2.arm_fiber29. -/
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

theorem arms {K : ℕ} (hk : 10 ≤ K) {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/10) :
    let r := firstRank (K:=K) (by omega) δ (-64)
    ∀ᶠ N : ℝ in atTop, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {m : ℕ} (F : Finset (Sym2 V)) {M c B : ℝ}, 0 < M → 0 < c →
      ∀ w : Sym2 V → ℝ, (∀ e, 0 ≤ w e) → ∀ (wl : Sym2 V → Fin m → ℝ),
      (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
      (∀ j ≤ r, rankSum F (weightP (G:=G) M c B (Real.log N) w wl) j ≤ N ^ rankThreshold K δ j) →
      ∀ s : Finset G.Subgraph, (∀ D ∈ s, D.Connected ∧ D.coe.IsAcyclic ∧
        (∃ z, ∀ v, D.coe.dist z v ≤ 2) ∧ (D.edgeSet.ncard:ℝ) ≤ 2*Real.log N) →
      (∑ D ∈ s, ∏ e ∈ (Set.toFinite D.edgeSet).toFinset, w e) ≤ N ^ (5 + 4/c^2) := by
  intro r
  let g := firstRank (K:=K) (by omega) δ (-30)
  filter_upwards [penalized.{u} hk hd hu,eventually_gt_atTop 1,
    eventually_ge_atTop (2*((g:ℝ)+1))] with N all hn hn'
  intro V _ G m F M c B hm hc w hw wl hw' hs hz s hs'
  let W : (ConnStampedSubgraph G (Fin m)) → ℝ := weightP M c B (Real.log N) w wl
  have np : 0 < N := by linarith
  have bound : ∑ X : (ConnStampedSubgraph G (Fin m)) with flat29 X, W X ≤ N^(5:ℝ) := by
    refine (all F hm w hw wl hw' hz _ (fun X hx => (Finset.mem_filter.mp hx).2.1)).trans ?_
    calc
      _ ≤ N ^ (1:ℝ) * N^(1+δ) := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_right hn' (by positivity)
      _ ≤ _ := by
        rw [←Real.rpow_add np]
        exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)
  rw [add_comm (5:ℝ),Real.rpow_add np]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (Real.rpow_pos_of_pos np _).le)
  let f := fun D : G.Subgraph => ∑ X : (ConnStampedSubgraph G (Fin m)) with flat29 X ∧ X.1.sub = D, W X
  refine le_trans (b:=∑ D ∈ s, N^(4/c^2)*f D) (Finset.sum_le_sum ?_) ?_
  · intro D hD
    obtain ⟨conn,acy,⟨z,d⟩,size⟩ := hs' D hD
    exact arm_fiber29 hm hc hn w hw wl hw' hs D conn acy z d size
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold f
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro X _
  have nn : 0 ≤ W X := weightP_nonneg _ _ _ _ _ _ hw' X
  by_cases h : flat29 X
  · simp [h]; split <;> simp [nn]
  · simp [h]

end
end CoulombR12.PieceDetails
