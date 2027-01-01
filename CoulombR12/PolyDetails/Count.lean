import CoulombR12.PolyDetails.Branches

/-! Count the exact splitting nodes. The per-level covering argument for ordered pairs from R3 applies because the density is smaller. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.PolyDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}

theorem split_count (TG : TestGroup k) (hs : 0 < TG.t₁) (hδ1 : TG.N⁻¹ ≤ δ)
    (cp : 1 ≤ C) (Cbad : ℕ)
    (hBad : ∀ m : ℕ, (TG.t₁/(2:ℝ)^m)^2*(1+TG.L₀) ≤ 1/2 →
      (Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval TG m j)).card ≤ Cbad) :
    ((branches TG δ C).card:ℝ) ≤ 2 * TG.t₁ / δ + 2 * TG.t₁ / Real.sqrt (1/(2*(1+TG.L₀))) +
        (Cbad:ℝ)*((ceiling TG:ℝ)+1) := by
  let D := ceiling TG
  let nodes := dyadicNodes D
  let badNodes := branches TG δ C
  let longNodes := nodes.filter (fun p : ℕ × ℕ => δ < TG.t₁ / (2 : ℝ) ^ p.1)
  let c0 : ℝ := Real.sqrt (1 / (2 * (1 + TG.L₀)))
  let baseNodes := nodes.filter (fun p : ℕ × ℕ => c0 < TG.t₁ / (2 : ℝ) ^ p.1)
  let deepNodes := nodes.filter (fun p : ℕ × ℕ =>
    ((TG.t₁ / (2 : ℝ) ^ p.1) ^ 2 * (1 + TG.L₀) ≤ 1 / 2) ∧
      badDyadicInterval TG p.1 p.2)
  have hbad_sub : badNodes ⊆ (longNodes ∪ baseNodes) ∪ deepNodes := by
    intro p hp
    rw [show badNodes = nodes.filter (fun p => ¬terminal TG δ C p.1 p.2) from rfl, Finset.mem_filter] at hp
    rcases hp with ⟨hpnode, hnotgood⟩
    have hpInfo := mem_dyadicNodes.mp hpnode
    by_cases hlong : δ < TG.t₁ / (2 : ℝ) ^ p.1
    · rw [Finset.mem_union]
      left
      rw [Finset.mem_union]
      left
      exact Finset.mem_filter.mpr ⟨hpnode, hlong⟩
    · push Not at hlong
      have hbadB : badDyadicInterval TG p.1 p.2 := by
        have e := (scale_eq (dyad_sub TG hpInfo.2) (dyadicLeft_le_right hs.le _ _)).2.2
        have x : C < width TG p.1 ^ 2 * value TG p.1 p.2 :=
          lt_of_not_ge fun v => hnotgood ⟨hlong,v⟩
        unfold badDyadicInterval
        rw [dyadic_length]
        exact (cp.trans_lt x).trans_le (mul_le_mul_of_nonneg_left e (sq_nonneg _))
      by_cases hbase : (TG.t₁ / (2 : ℝ) ^ p.1) ^ 2 * (1 + TG.L₀) ≤ 1 / 2
      · rw [Finset.mem_union]
        right
        refine Finset.mem_filter.mpr ⟨hpnode, hbase, ?_⟩
        exact hbadB
      · push Not at hbase
        rw [Finset.mem_union]
        left
        rw [Finset.mem_union]
        right
        refine Finset.mem_filter.mpr ⟨hpnode, ?_⟩
        have hpos : (0 : ℝ) < 1 + TG.L₀ := by linarith [TG.hL₀]
        have hsq : 1 / (2 * (1 + TG.L₀)) < (TG.t₁ / (2 : ℝ) ^ p.1) ^ 2 := by
          field_simp [ne_of_gt hpos] at hbase ⊢
          nlinarith
        have hlen_nn : 0 ≤ TG.t₁ / (2 : ℝ) ^ p.1 := by positivity
        exact (Real.sqrt_lt (by positivity : (0 : ℝ) ≤ 1 / (2 * (1 + TG.L₀)))
          hlen_nn).mpr hsq
  have hlong_card : (longNodes.card : ℝ) ≤ 2 * TG.t₁ / δ := by
    have hδpos : 0 < δ := lt_of_lt_of_le (inv_pos.mpr TG.hN) hδ1
    exact card_nodes_length_gt_le D hs hδpos
  have hbase_card : (baseNodes.card : ℝ) ≤ 2 * TG.t₁ / c0 := by
    have hc0pos : 0 < c0 := by
      have hpos : (0 : ℝ) < 1 / (2 * (1 + TG.L₀)) := by
        have : (0 : ℝ) < 1 + TG.L₀ := by linarith [TG.hL₀]
        positivity
      exact Real.sqrt_pos.mpr hpos
    exact card_nodes_length_gt_le D hs hc0pos
  have hdeep_card : deepNodes.card ≤ Cbad * (D + 1) := by
    let baseCond : ℕ → Prop := fun m =>
      ((TG.t₁ / (2 : ℝ) ^ m) ^ 2 * (1 + TG.L₀) ≤ 1 / 2)
    let levelDeep : ℕ → Finset (ℕ × ℕ) := fun m =>
      if baseCond m then
        (dyadicLevelNodes m).filter (fun p => badDyadicInterval TG p.1 p.2)
      else ∅
    have hdeep_sub : deepNodes ⊆ (Finset.range (D + 1)).biUnion levelDeep := by
      rintro ⟨m, j⟩ hp
      rw [Finset.mem_filter] at hp
      rcases hp with ⟨hpnode, hbaseCond, hbad⟩
      have hmj := mem_dyadicNodes.mp hpnode
      refine Finset.mem_biUnion.mpr ⟨m, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · have hbaseCond' : baseCond m := hbaseCond
        simp only [levelDeep, hbaseCond', ite_true]
        rw [Finset.mem_filter]
        exact ⟨(mem_dyadicLevelNodes).mpr hmj.2, hbad⟩
    have hlevel_card : ∀ m, (levelDeep m).card ≤ Cbad := by
      intro m
      by_cases hcond : baseCond m
      · simp only [levelDeep, hcond, ite_true]
        exact card_bad_dyadicLevelNodes_le TG m Cbad (hBad m hcond)
      · simp [levelDeep, hcond]
    have h1 : deepNodes.card ≤ ((Finset.range (D + 1)).biUnion levelDeep).card :=
      Finset.card_le_card hdeep_sub
    have h2 : ((Finset.range (D + 1)).biUnion levelDeep).card ≤
        ∑ m ∈ Finset.range (D + 1), (levelDeep m).card := Finset.card_biUnion_le
    have h3 : (∑ m ∈ Finset.range (D + 1), (levelDeep m).card) ≤
        ∑ _m ∈ Finset.range (D + 1), Cbad :=
      Finset.sum_le_sum fun m _ => hlevel_card m
    have h4 : (∑ _m ∈ Finset.range (D + 1), Cbad) = Cbad * (D + 1) := by
      rw [mul_comm]
      simp
    exact h1.trans (h2.trans (h3.trans_eq h4))
  have hbad_card_nat : badNodes.card ≤ longNodes.card + baseNodes.card + deepNodes.card := by
    have h1 : badNodes.card ≤ ((longNodes ∪ baseNodes) ∪ deepNodes).card :=
      Finset.card_le_card hbad_sub
    have h2 : ((longNodes ∪ baseNodes) ∪ deepNodes).card ≤
        (longNodes ∪ baseNodes).card + deepNodes.card := Finset.card_union_le _ _
    have h3 : (longNodes ∪ baseNodes).card ≤ longNodes.card + baseNodes.card :=
      Finset.card_union_le _ _
    omega
  have hbadR : (badNodes.card : ℝ) ≤ 2 * TG.t₁ / δ + 2 * TG.t₁ / c0 +
      (Cbad : ℝ) * (D + 1) := by
    have hdeepR : (deepNodes.card : ℝ) ≤ (Cbad : ℝ) * (D + 1) := by
      exact_mod_cast hdeep_card
    have hcast : (badNodes.card : ℝ) ≤
        (longNodes.card : ℝ) + (baseNodes.card : ℝ) + (deepNodes.card : ℝ) := by
      exact_mod_cast hbad_card_nat
    linarith [hlong_card, hbase_card, hdeepR, hcast]
  exact hbadR

end
end CoulombR12.PolyDetails
