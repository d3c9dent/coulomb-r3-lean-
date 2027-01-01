import CoulombR12.StampDetails.Vertex

/-! Global edge allocation with the incidence rule in the revised proof. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.StampDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type*} {s : Finset V} {a b c : V} {t : V → ℝ}

variable [Fintype V] {G : SimpleGraph V}

/-- The edge sum argument of Section2.stampVariation_edge_allocation, with the
incidences now given by the ordered-triple rule of the revised proof. -/
theorem allocation {m : ℕ} (H : StampedSubgraph G (Fin m)) :
    ∃ (μ : V → V → ℝ) (a : Sym2 V → ℝ),
      (∀ v, rule (subNhd (doublePrune H.sub) v) (fun w => normStamp H s(v,w)) (μ v)) ∧
      (∀ v w, s(v,w) ∈ (doublePrune H.sub).edgeSet → a s(v,w) = μ v w + μ w v) ∧
      (∀ e, 0 ≤ a e ∧ a e ≤ 2) ∧
      (∀ e, e ∉ (doublePrune H.sub).edgeSet → a e = 0) ∧
      (∑ e ∈ edgeFinset H, a e = stampVariation H) ∧
      (∀ J : StampedSubgraph G (Fin m), J ≤ H →
        stampVariation J ≤ ∑ e ∈ edgeFinset J, a e) := by
  -- Choose local vertex-incidence allocations `μ v` for every vertex `v`
  choose μ hμ using vertex H
  have hμ_bd := fun v => (hμ v).2.1
  have hμ_sum := fun v => (hμ v).2.2.2.1
  have hμ_sub := fun v => (hμ v).2.2.2.2
  let a : Sym2 V → ℝ := fun e =>
    if e ∈ (doublePrune H.sub).edgeSet then
      Sym2.lift ⟨fun u w => μ u w + μ w u, fun _ _ => add_comm _ _⟩ e
    else 0
  have ha_bd : ∀ e, 0 ≤ a e ∧ a e ≤ 2 := by
    intro e
    dsimp [a]
    split_ifs
    · induction e using Sym2.ind with
      | _ u w =>
        simp only [Sym2.lift_mk]
        exact ⟨add_nonneg (hμ_bd u w).1 (hμ_bd w u).1,
          by linarith [(hμ_bd u w).2, (hμ_bd w u).2]⟩
    · exact ⟨le_rfl, by norm_num⟩
  have ha_out : ∀ e, e ∉ (doublePrune H.sub).edgeSet → a e = 0 := by
    intro e he; simp [a, he]
  -- Sum of `a` over `E(H)` equals `u(H)`
  have hsum_core : ∑ e ∈ (Set.toFinite (doublePrune H.sub).edgeSet).toFinset, a e =
      stampVariation H := by
    have hcongr : ∑ e ∈ (Set.toFinite (doublePrune H.sub).edgeSet).toFinset, a e =
        ∑ e ∈ (Set.toFinite (doublePrune H.sub).edgeSet).toFinset,
          Sym2.lift ⟨fun u w => μ u w + μ w u, fun _ _ => add_comm _ _⟩ e := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Set.Finite.mem_toFinset] at he
      simp [a, he]
    rw [hcongr, ← sum_subNhd_eq_sum_edgeFinset (doublePrune H.sub) μ]
    unfold stampVariation
    exact Finset.sum_congr rfl fun v _ => hμ_sum v
  have hsum_H : ∑ e ∈ edgeFinset H, a e = stampVariation H := by
    rw [← hsum_core]
    symm
    apply Finset.sum_subset
    · intro e he
      rw [Set.Finite.mem_toFinset] at he
      rw [mem_edgeFinset]
      exact SimpleGraph.Subgraph.edgeSet_mono (doublePrune_le H.sub) he
    · intro e _ he
      rw [Set.Finite.mem_toFinset] at he
      exact ha_out e he
  refine ⟨μ,a,fun v => (hμ v).1,?_,ha_bd,ha_out,hsum_H,?_⟩
  · intro v w hw
    simp [a,hw]
  -- For any `J ≤ H`, `u(J) ≤ ∑_{e ∈ E(J)} a e`
  intro J hJH
  have hdp : doublePrune J.sub ≤ doublePrune H.sub := doublePrune_mono hJH.1
  have hsumJ_ge : ∑ e ∈ (Set.toFinite (doublePrune J.sub).edgeSet).toFinset, a e ≤
      ∑ e ∈ edgeFinset J, a e := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro e he
      rw [Set.Finite.mem_toFinset] at he
      rw [mem_edgeFinset]
      exact SimpleGraph.Subgraph.edgeSet_mono (doublePrune_le J.sub) he
    · intro e _ _; exact (ha_bd e).1
  have hsumJ_eq : ∑ e ∈ (Set.toFinite (doublePrune J.sub).edgeSet).toFinset, a e =
      ∑ v : V, ∑ w ∈ subNhd (doublePrune J.sub) v, μ v w := by
    rw [sum_subNhd_eq_sum_edgeFinset (doublePrune J.sub) μ]
    apply Finset.sum_congr rfl
    intro e he
    rw [Set.Finite.mem_toFinset] at he
    have heH : e ∈ (doublePrune H.sub).edgeSet := SimpleGraph.Subgraph.edgeSet_mono hdp he
    simp [a, heH]
  refine le_trans ?_ hsumJ_ge
  rw [hsumJ_eq]
  unfold stampVariation
  apply Finset.sum_le_sum
  intro v _
  have hsubN : subNhd (doublePrune J.sub) v ⊆ subNhd (doublePrune H.sub) v :=
    subNhd_subset_of_le hdp v
  obtain ⟨hge3, hge2⟩ := hμ_sub v (subNhd (doublePrune J.sub) v) hsubN
  unfold vertexVariation
  split_ifs with h3 h2
  · exact hge3 h3
  · obtain ⟨w₁, w₂, hne, hpair⟩ := Finset.card_eq_two.mp h2
    have hvw₁ : s(v, w₁) ∈ J.sub.edgeSet := by
      have hw₁ : w₁ ∈ subNhd (doublePrune J.sub) v := by rw [hpair]; simp
      simp only [subNhd, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁
      exact SimpleGraph.Subgraph.edgeSet_mono (doublePrune_le J.sub) hw₁
    have hvw₂ : s(v, w₂) ∈ J.sub.edgeSet := by
      have hw₂ : w₂ ∈ subNhd (doublePrune J.sub) v := by rw [hpair]; simp
      simp only [subNhd, Finset.mem_filter, Finset.mem_univ, true_and] at hw₂
      exact SimpleGraph.Subgraph.edgeSet_mono (doublePrune_le J.sub) hw₂
    have hpair_eq : (1 / 2 : ℝ) * ∑ u₁ ∈ subNhd (doublePrune J.sub) v,
        ∑ u₂ ∈ subNhd (doublePrune J.sub) v,
          |normStamp J s(v, u₁) - normStamp J s(v, u₂)| =
        |normStamp H s(v, w₁) - normStamp H s(v, w₂)| := by
      rw [hpair, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
      simp only [sub_self, abs_zero, zero_add, add_zero, abs_sub_comm (normStamp J s(v, w₂))]
      rw [normStamp_eq_of_le hJH hvw₁, normStamp_eq_of_le hJH hvw₂]
      ring
    rw [hpair_eq]
    exact hge2 w₁ w₂ (by rw [hpair]; simp) (by rw [hpair]; simp) hne
  · exact Finset.sum_nonneg fun w _ => (hμ_bd v w).1

end
end CoulombR12.StampDetails
