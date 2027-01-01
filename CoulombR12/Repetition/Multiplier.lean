import CoulombR3.Section3.WordsIntegral

/-! R12 needs clipped factors and separate constants on the low-height edges. Extend the ATG shortest-gap calculation to arbitrary measurable multipliers at least one. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.Repetition
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
variable {V : Type*} {E : Type*} {J : ℕ} {s : ℝ}

structure Multiplier (V : Type*) where
  val : Sym2 V → ℝ → ℝ
  one : ∀ e t, 1 ≤ val e t
  measurable : ∀ e, Measurable (val e)

def scale (U : Finset (Sym2 V)) (a : Multiplier V) (e : Sym2 V) (t : ℝ) :=
  if e ∈ U then a.val e t else 1

lemma scale_one (U : Finset (Sym2 V)) (a : Multiplier V) (e : Sym2 V) (t : ℝ) :
    1 ≤ scale U a e t := by
  unfold scale
  split
  · exact a.one e t
  exact le_rfl

lemma measurable_scale (U : Finset (Sym2 V)) (a : Multiplier V) (e : Sym2 V) :
    Measurable (scale U a e) := by
  unfold scale
  by_cases m : e ∈ U
  · simpa only [m,↓reduceIte] using a.measurable e
  simp [m,measurable_const]

variable [Fintype V] {G : SimpleGraph V}
theorem lag_product
    (D : G.Subgraph) (R : ℕ) {M_cap s T : ℝ} (hM : 1 ≤ M_cap) (hs0 : 0 ≤ s) (hsT : s ≤ T)
    (w w_tilde : Sym2 V → ℝ)
    (_hw : ∀ e ∈ D.edgeSet, 0 ≤ w e) (_hwt : ∀ e ∈ D.edgeSet, 0 ≤ w_tilde e)
    (U U_tilde : Finset (Sym2 V))
    (hU_sub : U ⊆ (Set.toFinite D.edgeSet).toFinset)
    (hUt_sub : U_tilde ⊆ (Set.toFinite D.edgeSet).toFinset)
    (a b : Multiplier V)
    (t : (Set.toFinite D.edgeSet).toFinset → ℝ)
    (ht : ∀ e, t e ∈ Set.Icc 0 s)
    (hrx1 : let D_e := (Set.toFinite D.edgeSet).toFinset
      let eFin : Fin D_e.card ≃ D_e := (Fintype.equivFinOfCardEq (Fintype.card_coe D_e)).symm
      let sv : Fin D_e.card → ℝ := (fun i => t (eFin i)) ∘ Tuple.sort (fun i => t (eFin i))
      let d : Fin (D_e.card - 1) → ℝ := fun p => sv ⟨p.val + 1, by omega⟩ - sv ⟨p.val, by omega⟩
      let s_ext : Sym2 V → ℝ := fun e => if h : e ∈ D_e then t ⟨e, h⟩ else 0
      (∏ p ∈ shortestGapSet R (D_e.card - 1) d, min 1 (M_cap * d p)) ≤
          capFactor M_cap w D * ∏ e ∈ U, (a.val e (s_ext e)))
    (hrx2 : let D_e := (Set.toFinite D.edgeSet).toFinset
      let eFin : Fin D_e.card ≃ D_e := (Fintype.equivFinOfCardEq (Fintype.card_coe D_e)).symm
      let sv : Fin D_e.card → ℝ := (fun i => t (eFin i)) ∘ Tuple.sort (fun i => t (eFin i))
      let d : Fin (D_e.card - 1) → ℝ := fun p => sv ⟨p.val + 1, by omega⟩ - sv ⟨p.val, by omega⟩
      let s_ext : Sym2 V → ℝ := fun e => if h : e ∈ D_e then t ⟨e, h⟩ else 0
      (∏ p ∈ shortestGapSet R (D_e.card - 1) d, min 1 (M_cap * d p)) ≤
          capFactor M_cap w_tilde D * ∏ e ∈ U_tilde, (b.val e (s_ext e))) :
    sortedKeptGapProd (Set.toFinite D.edgeSet).toFinset t ≤
      (max 1 T) ^ R * walkLn R (Set.toFinite D.edgeSet).toFinset.card T *
        Real.sqrt (capFactor M_cap w D * capFactor M_cap w_tilde D) *
        ∏ e : (Set.toFinite D.edgeSet).toFinset,
          Real.sqrt (scale U a e.val (t e) * scale U_tilde b e.val (t e)) := by
  let D_e := (Set.toFinite D.edgeSet).toFinset
  set eFin : Fin D_e.card ≃ D_e := (Fintype.equivFinOfCardEq (Fintype.card_coe D_e)).symm
  set vals : Fin D_e.card → ℝ := fun i => t (eFin i)
  set sv : Fin D_e.card → ℝ := vals ∘ Tuple.sort vals
  have hsv_mono : Monotone sv := Tuple.monotone_sort vals
  set d : Fin (D_e.card - 1) → ℝ := fun p => sv ⟨p.val + 1, by omega⟩ - sv ⟨p.val, by omega⟩
  set J : Finset (Fin (D_e.card - 1)) := shortestGapSet R (D_e.card - 1) d
  set s_ext : Sym2 V → ℝ := fun e => if h : e ∈ D_e then t ⟨e, h⟩ else 0
  have hT0 : 0 ≤ T := hs0.trans hsT
  have hd_nn : ∀ p : Fin (D_e.card - 1), 0 ≤ d p := fun p =>
    sub_nonneg.mpr (hsv_mono (Nat.le_succ p.val))
  have hsv_bounds : ∀ i : Fin D_e.card, 0 ≤ sv i ∧ sv i ≤ T := fun i =>
    ⟨(ht _).1, (ht _).2.trans hsT⟩
  have hd_le_T : ∀ p : Fin (D_e.card - 1), d p ≤ T := fun p => by
    have h1 := (hsv_bounds ⟨p.val, by omega⟩).1
    have h2 := (hsv_bounds ⟨p.val + 1, by omega⟩).2
    dsimp only [d]; linarith
  have hM_pos : 0 < M_cap := lt_of_lt_of_le zero_lt_one hM
  -- Invoke `lemma_2_10_lags` in both copies!
  have hlags1 : (∏ p ∈ J, min 1 (M_cap * d p)) ≤
      capFactor M_cap w D * ∏ e ∈ U, (a.val e (s_ext e)) :=
    hrx1
  have hlags2 : (∏ p ∈ J, min 1 (M_cap * d p)) ≤
      capFactor M_cap w_tilde D * ∏ e ∈ U_tilde, (b.val e (s_ext e)) :=
    hrx2
  -- Rewrite the `U` and `U_tilde` products as products of `scale` over `D_e`
  have hA1_eq : (∏ e ∈ U, (a.val e (s_ext e))) =
      ∏ e : D_e, scale U a e.val (t e) := by
    trans (∏ e ∈ D_e, scale U a e (s_ext e))
    · symm
      rw [← Finset.prod_subset hU_sub (fun e _ he => by simp [scale, he])]
      exact Finset.prod_congr rfl fun e he => by simp [scale, he]
    · rw [← Finset.prod_coe_sort D_e (fun e => scale U a e (s_ext e))]
      exact Finset.prod_congr rfl fun e _ => by simp [s_ext,e.2]
      
        
  have hA2_eq : (∏ e ∈ U_tilde, (b.val e (s_ext e))) =
      ∏ e : D_e, scale U_tilde b e.val (t e) := by
    trans (∏ e ∈ D_e, scale U_tilde b e (s_ext e))
    · symm
      rw [← Finset.prod_subset hUt_sub (fun e _ he => by simp [scale, he])]
      refine Finset.prod_congr rfl fun e he => by simp [scale, he]
    · rw [← Finset.prod_coe_sort D_e (fun e => scale U_tilde b e (s_ext e))]
      refine Finset.prod_congr rfl fun e _ => by simp [s_ext, e.2]
  rw [hA1_eq] at hlags1
  rw [hA2_eq] at hlags2
  -- Bound `∏ p ∈ J, d p ≤ (max 1 T)^R * ∏ p ∈ J, min 1 (M_cap * d p)`
  have hmax_ge1 : 1 ≤ max (1 : ℝ) T := le_max_left 1 T
  have hJ_le_min : (∏ p ∈ J, d p) ≤ (max 1 T) ^ R * ∏ p ∈ J, min 1 (M_cap * d p) := by
    have hpt : ∀ p ∈ J, d p ≤ max 1 T * min 1 (M_cap * d p) := by
      intro p _
      by_cases h1 : M_cap * d p ≤ 1
      · rw [min_eq_right h1]
        calc d p = 1 * d p := (one_mul _).symm
          _ ≤ M_cap * d p := mul_le_mul_of_nonneg_right hM (hd_nn p)
          _ = 1 * (M_cap * d p) := (one_mul _).symm
          _ ≤ max 1 T * (M_cap * d p) :=
              mul_le_mul_of_nonneg_right hmax_ge1 (mul_nonneg hM_pos.le (hd_nn p))
      · push Not at h1
        rw [min_eq_left h1.le, mul_one]
        exact (hd_le_T p).trans (le_max_right 1 T)
    have h1 : (∏ p ∈ J, d p) ≤ ∏ p ∈ J, (max 1 T * min 1 (M_cap * d p)) :=
      Finset.prod_le_prod₀ (fun p _ => hd_nn p) hpt
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
    have hJcard : J.card ≤ R := by rw [card_shortestGapSet]; exact min_le_left _ _
    have hpow : (max 1 T) ^ J.card ≤ (max 1 T) ^ R := pow_le_pow_right₀ hmax_ge1 hJcard
    have hmin_nn : 0 ≤ ∏ p ∈ J, min 1 (M_cap * d p) :=
      Finset.prod_nonneg fun p _ => le_min zero_le_one (mul_nonneg hM_pos.le (hd_nn p))
    exact h1.trans (mul_le_mul_of_nonneg_right hpow hmin_nn)
  -- Bound `∏ p ∈ J, min 1 (M_cap * d p)` via geometric mean of `hlags1` and `hlags2`
  have hA1_nn : 0 ≤ ∏ e : D_e, scale U a e.val (t e) :=
    Finset.prod_nonneg fun e _ => zero_le_one.trans (scale_one U a e.val (t e))
  have hA2_nn : 0 ≤ ∏ e : D_e, scale U_tilde b e.val (t e) :=
    Finset.prod_nonneg fun e _ => zero_le_one.trans (scale_one U_tilde b e.val (t e))
  have hb1_nn : 0 ≤ capFactor M_cap w D := (capFactor_pos M_cap w D).le
  have hb2_nn : 0 ≤ capFactor M_cap w_tilde D := (capFactor_pos M_cap w_tilde D).le
  have hmin_nn : 0 ≤ ∏ p ∈ J, min 1 (M_cap * d p) :=
    Finset.prod_nonneg fun p _ => le_min zero_le_one (mul_nonneg hM_pos.le (hd_nn p))
  have hgm : (∏ p ∈ J, min 1 (M_cap * d p)) ≤
      Real.sqrt (capFactor M_cap w D * capFactor M_cap w_tilde D) *
        ∏ e : D_e, Real.sqrt (scale U a e.val (t e) * scale U_tilde b e.val (t e)) := by
    have hsq : (∏ p ∈ J, min 1 (M_cap * d p)) ^ 2 ≤
        (capFactor M_cap w D * capFactor M_cap w_tilde D) *
          ((∏ e : D_e, scale U a e.val (t e)) * ∏ e : D_e, scale U_tilde b e.val (t e)) := by
      have hmul := mul_le_mul hlags1 hlags2 hmin_nn (mul_nonneg hb1_nn hA1_nn)
      nlinarith [sq (∏ p ∈ J, min 1 (M_cap * d p))]
    have hsqrt_prod :
        Real.sqrt ((∏ e : D_e, scale U a e.val (t e)) *
            ∏ e : D_e, scale U_tilde b e.val (t e)) =
        ∏ e : D_e, Real.sqrt (scale U a e.val (t e) * scale U_tilde b e.val (t e)) := by
      rw [← Finset.prod_mul_distrib]
      have hnonneg : ∀ e : D_e, 0 ≤ scale U a e.val (t e) * scale U_tilde b e.val (t e) :=
        fun e => mul_nonneg (zero_le_one.trans (scale_one U a e.val (t e)))
          (zero_le_one.trans (scale_one U_tilde b e.val (t e)))
      have hsq_eq : (∏ e : D_e, Real.sqrt (scale U a e.val (t e) * scale U_tilde b e.val (t e))) ^ 2 =
          ∏ e : D_e, scale U a e.val (t e) * scale U_tilde b e.val (t e) := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun e _ => Real.sq_sqrt (hnonneg e)
      rw [← hsq_eq, Real.sqrt_sq (Finset.prod_nonneg fun e _ => Real.sqrt_nonneg _)]
    rw [← hsqrt_prod, ← Real.sqrt_mul (mul_nonneg hb1_nn hb2_nn), ← Real.sqrt_sq hmin_nn]
    exact Real.sqrt_le_sqrt hsq
  -- Bound the remaining `J_n` gaps via `prod_remaining_gaps_le_walkLn` (AM–GM)
  have hrem_sum : ∑ p ∈ Finset.univ \ J, d p ≤ T := by
    calc ∑ p ∈ Finset.univ \ J, d p
        ≤ ∑ p : Fin (D_e.card - 1), d p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hd_nn p
      _ ≤ T := sum_gaps_ofFn_le sv hsv_mono hT0 (fun i => (hsv_bounds i).1) (fun i => (hsv_bounds i).2)
  have hrem : (∏ p ∈ Finset.univ \ J, d p) ≤ walkLn R D_e.card T :=
    prod_remaining_gaps_le_walkLn R D_e.card hT0 (Finset.univ \ J)
      (card_compl_shortestGapSet R D_e.card d) d (fun p _ => hd_nn p) hrem_sum
  -- Combine!
  change orderedGapProd (List.ofFn sv) ≤ _
  rw [orderedGapProd_ofFn_eq_prod sv hsv_mono]
  have hsplit : (∏ p : Fin (D_e.card - 1), d p) = (∏ p ∈ J, d p) * ∏ p ∈ Finset.univ \ J, d p := by
    rw [← Finset.prod_sdiff (Finset.subset_univ J), mul_comm]
  rw [hsplit]
  have hJ_bd : (∏ p ∈ J, d p) ≤
      (max 1 T) ^ R *
        (Real.sqrt (capFactor M_cap w D * capFactor M_cap w_tilde D) *
          ∏ e : D_e, Real.sqrt (scale U a e.val (t e) * scale U_tilde b e.val (t e))) :=
    hJ_le_min.trans (mul_le_mul_of_nonneg_left hgm (pow_nonneg (by positivity) R))
  have hrem_nn : 0 ≤ ∏ p ∈ Finset.univ \ J, d p := Finset.prod_nonneg fun p _ => hd_nn p
  have h1 := mul_le_mul hJ_bd hrem hrem_nn (by positivity)
  linarith [show (max 1 T) ^ R *
      (Real.sqrt (capFactor M_cap w D * capFactor M_cap w_tilde D) *
        ∏ e : D_e, Real.sqrt (scale U a e.val (t e) * scale U_tilde b e.val (t e))) *
      walkLn R D_e.card T =
      (max 1 T) ^ R * walkLn R D_e.card T *
        Real.sqrt (capFactor M_cap w D * capFactor M_cap w_tilde D) *
        ∏ e : D_e, Real.sqrt (scale U a e.val (t e) * scale U_tilde b e.val (t e)) by ring]

end
end CoulombR12.Repetition
