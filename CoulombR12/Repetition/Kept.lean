import CoulombR12.Repetition.Multiplier

/-! Keep the geometric mean of the lag multipliers on high-weight cycles. This avoids the stronger single-multiplier estimate for a non-isolated second history. Adapted from ATG WordsIntegral. -/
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
variable [Fintype V] {G : SimpleGraph V}

private lemma lintegral_biUnion_finset_le' {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) (t : β → Set α) (f : α → ℝ≥0∞) :
    (∫⁻ x in ⋃ i ∈ s, t i, f x ∂μ) ≤ ∑ i ∈ s, ∫⁻ x in t i, f x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (MeasureTheory.lintegral_union_le f (t a) _).trans (add_le_add le_rfl ih)

theorem geometric
    {m R M m₁ : ℕ} (hm : 0 < m)
    (D : G.Subgraph) (Reg : Set (Sym2 V))
    (hmatch : IsMatching (fun e₁ e₂ : Sym2 V => e₁ ≠ e₂ ∧ ∃ v : V, v ∈ e₁ ∧ v ∈ e₂)
      (D.edgeSet \ Reg))
    (hR : (Set.toFinite D.edgeSet).toFinset.card + 1 ≤ (Set.toFinite D.verts).toFinset.card + R)
    (hn : (Set.toFinite D.edgeSet).toFinset.card ≤ 200 * m)
    {M_cap s T A₀ L_val C_mix C_sec C_star : ℝ}
    (hM : 1 ≤ M_cap) (hs0 : 0 ≤ s) (hsT : s ≤ T)
    (hA₀ : 0 < A₀) (hL : 0 < L_val) (hCmix : 0 ≤ C_mix) (hCsec : 0 < C_sec)
    (k : Sym2 V → ℝ → ℝ≥0∞) (hk : ∀ e, Measurable (k e))
    (binOf : ℝ → Fin m) (hbin_meas : Measurable binOf)
    (hbin_mono : ∀ x y, x ∈ Set.Icc 0 s → y ∈ Set.Icc 0 s → x ≤ y → binOf x ≤ binOf y)
    (w_blk w_tilde_blk : Sym2 V → Fin m → ℝ)
    (hw_blk : ∀ e l, 0 ≤ w_blk e l) (hwt_blk : ∀ e l, 0 ≤ w_tilde_blk e l)
    (U U_tilde : Finset (Sym2 V))
    (hU_sub : U ⊆ (Set.toFinite D.edgeSet).toFinset)
    (hUt_sub : U_tilde ⊆ (Set.toFinite D.edgeSet).toFinset)
    (hCstar : 409 + 144 * (R : ℝ) + 8 * (M : ℝ) + 2 * ((U ∪ U_tilde).card : ℝ) ≤ C_star)
    (a b : Multiplier V)
    -- Product estimate of `l:lags` for all kept time tuples `t ∈ [0, s]^{D_e}`
    (hrx1 : ∀ t : (Set.toFinite D.edgeSet).toFinset → ℝ, (∀ e, t e ∈ Set.Icc 0 s) →
      let D_e := (Set.toFinite D.edgeSet).toFinset
      let eFin : Fin D_e.card ≃ D_e := (Fintype.equivFinOfCardEq (Fintype.card_coe D_e)).symm
      let sv : Fin D_e.card → ℝ := (fun i => t (eFin i)) ∘ Tuple.sort (fun i => t (eFin i))
      let d : Fin (D_e.card - 1) → ℝ := fun p => sv ⟨p.val + 1, by omega⟩ - sv ⟨p.val, by omega⟩
      let s_ext : Sym2 V → ℝ := fun e => if h : e ∈ D_e then t ⟨e, h⟩ else 0
      (∏ p ∈ shortestGapSet R (D_e.card - 1) d, min 1 (M_cap * d p)) ≤
          capFactor M_cap (fun e => ∑ l : Fin m, w_blk e l) D * ∏ e ∈ U, (a.val e (s_ext e)))
    (hrx2 : ∀ t : (Set.toFinite D.edgeSet).toFinset → ℝ, (∀ e, t e ∈ Set.Icc 0 s) →
      let D_e := (Set.toFinite D.edgeSet).toFinset
      let eFin : Fin D_e.card ≃ D_e := (Fintype.equivFinOfCardEq (Fintype.card_coe D_e)).symm
      let sv : Fin D_e.card → ℝ := (fun i => t (eFin i)) ∘ Tuple.sort (fun i => t (eFin i))
      let d : Fin (D_e.card - 1) → ℝ := fun p => sv ⟨p.val + 1, by omega⟩ - sv ⟨p.val, by omega⟩
      let s_ext : Sym2 V → ℝ := fun e => if h : e ∈ D_e then t ⟨e, h⟩ else 0
      (∏ p ∈ shortestGapSet R (D_e.card - 1) d, min 1 (M_cap * d p)) ≤
          capFactor M_cap (fun e => ∑ l : Fin m, w_tilde_blk e l) D * ∏ e ∈ U_tilde, (b.val e (s_ext e)))
    -- Width-mixing bound `(eq:widthmix)` on `e ∈ U ∪ Ũ`
    (hwidthmix : ∀ e ∈ U ∪ U_tilde,
      (∫⁻ x in Set.Icc 0 s, k e x * ENNReal.ofReal
          (Real.sqrt (scale U a e x * scale U_tilde b e x))) ≤
        ENNReal.ofReal (C_mix * Real.sqrt ((∑ l : Fin m, w_blk e l) * (∑ l : Fin m, w_tilde_blk e l))))
    -- Secant bound `(eq:secant)` on `e ∈ D_e \ (U ∪ Ũ)` and every bin `l : Fin m`
    (hsecant : ∀ e ∈ (Set.toFinite D.edgeSet).toFinset \ (U ∪ U_tilde), ∀ l : Fin m,
      (∫⁻ x in Set.Icc 0 s ∩ binOf ⁻¹' {l}, k e x) ≤
        ENNReal.ofReal (C_sec * A₀ * L_val *
          Real.sqrt ((w_blk e l + prevWeight w_blk e l) *
                     (w_tilde_blk e l + prevWeight w_tilde_blk e l)))) :
    let D_e := (Set.toFinite D.edgeSet).toFinset
    let w_tot := fun e => ∑ l : Fin m, w_blk e l
    let w_tilde_tot := fun e => ∑ l : Fin m, w_tilde_blk e l
    (∫⁻ t in {t : D_e → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧
          IsWalkRealized G D Reg m₁ M binOf s (fun e => binOf (t e))},
        (∏ e : D_e, k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D_e t)) ≤
      ENNReal.ofReal (
        (max 1 T) ^ R * walkLn R D_e.card T *
        (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ (U ∪ U_tilde).card *
        (2 * C_sec * A₀ * L_val) ^ D_e.card *
        Real.sqrt (supportF hm D (capFactor M_cap w_tot D) w_blk C_star *
                   supportF hm D (capFactor M_cap w_tilde_tot D) w_tilde_blk C_star)) := by
  intro D_e w_tot w_tilde_tot
  set E_exc : Finset (Sym2 V) := U ∪ U_tilde
  set E_good : Finset (Sym2 V) := D_e \ E_exc
  have hE_exc_sub : E_exc ⊆ D_e := Finset.union_subset hU_sub hUt_sub
  have hw_tot_nn : ∀ e ∈ D.edgeSet, 0 ≤ w_tot e := fun e _ =>
    Finset.sum_nonneg fun l _ => hw_blk e l
  have hwt_tot_nn : ∀ e ∈ D.edgeSet, 0 ≤ w_tilde_tot e := fun e _ =>
    Finset.sum_nonneg fun l _ => hwt_blk e l
  have hT0 : 0 ≤ T := hs0.trans hsT
  -- Constant prefactor from Step 1
  set b_prod : ℝ := Real.sqrt (capFactor M_cap w_tot D * capFactor M_cap w_tilde_tot D)
  set pre1 : ℝ := (max 1 T) ^ R * walkLn R D_e.card T * b_prod
  have hpre1_nn : 0 ≤ pre1 :=
    mul_nonneg (mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left 1 T)) R)
      (walkLn_nonneg R D_e.card hT0)) (Real.sqrt_nonneg _)
  -- Define `RealizedGood : Finset (E_good → Fin m)` = projections of walk-realized bins onto `E_good`
  let RealizedGood : Finset (E_good → Fin m) :=
    Finset.univ.filter fun ℓ_g : E_good → Fin m =>
      ∃ ℓ : D_e → Fin m, IsWalkRealized G D Reg m₁ M binOf s ℓ ∧
        ∀ e : E_good, ℓ ⟨e.val, Finset.sdiff_subset e.2⟩ = ℓ_g e
  -- Step 2A: Pointwise apply `lag_product` and enlarge integration set to `⋃_{ℓ_g ∈ RealizedGood} box ℓ_g`
  let dom : (E_good → Fin m) → D_e → Set ℝ := fun ℓ_g e =>
    if h : e.val ∈ E_exc then Set.Icc 0 s
    else Set.Icc 0 s ∩ binOf ⁻¹' {ℓ_g ⟨e.val, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩}
  let box : (E_good → Fin m) → Set (D_e → ℝ) := fun ℓ_g =>
    {t | ∀ e : D_e, t e ∈ dom ℓ_g e}
  have hdom_meas : ∀ ℓ_g e, MeasurableSet (dom ℓ_g e) := by
    intro ℓ_g e
    dsimp only [dom]
    split_ifs
    · exact measurableSet_Icc
    · exact measurableSet_Icc.inter (hbin_meas (measurableSet_singleton _))
  have hbox_meas : ∀ ℓ_g, MeasurableSet (box ℓ_g) := by
    intro ℓ_g
    have : box ℓ_g = ⋂ e : D_e, (fun t : D_e → ℝ => t e) ⁻¹' dom ℓ_g e := by ext t; simp [box]
    rw [this]
    exact MeasurableSet.iInter fun e => (hdom_meas ℓ_g e).preimage (measurable_pi_apply e)
  let F_int : (D_e → ℝ) → ℝ≥0∞ := fun t =>
    ∏ e : D_e, (k e.val (t e) *
      ENNReal.ofReal (Real.sqrt (scale U a e.val (t e) * scale U_tilde b e.val (t e))))
  have hpt_step1 : ∀ t : D_e → ℝ, (∀ e, t e ∈ Set.Icc 0 s) →
      (∏ e : D_e, k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D_e t) ≤
        ENNReal.ofReal pre1 * F_int t := by
    intro t ht
    have hgap := lag_product D R hM hs0 hsT w_tot w_tilde_tot
      hw_tot_nn hwt_tot_nn U U_tilde hU_sub hUt_sub a b t ht
      (hrx1 t ht) (hrx2 t ht)
    have hofR : ENNReal.ofReal (sortedKeptGapProd D_e t) ≤
        ENNReal.ofReal pre1 *
          ∏ e : D_e, ENNReal.ofReal (Real.sqrt (scale U a e.val (t e) * scale U_tilde b e.val (t e))) := by
      refine (ENNReal.ofReal_le_ofReal hgap).trans ?_
      rw [ENNReal.ofReal_mul hpre1_nn,
        ENNReal.ofReal_prod_of_nonneg (fun e _ => Real.sqrt_nonneg _)]
    calc (∏ e : D_e, k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D_e t)
        ≤ (∏ e : D_e, k e.val (t e)) *
            (ENNReal.ofReal pre1 *
              ∏ e : D_e, ENNReal.ofReal (Real.sqrt (scale U a e.val (t e) * scale U_tilde b e.val (t e)))) :=
          mul_le_mul' le_rfl hofR
      _ = ENNReal.ofReal pre1 * F_int t := by
          dsimp only [F_int]
          rw [Finset.prod_mul_distrib, mul_left_comm]
  -- Check measurability of the integration region
  have hS_meas : MeasurableSet {t : D_e → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧
      IsWalkRealized G D Reg m₁ M binOf s (fun e => binOf (t e))} := by
    have hEq : {t : D_e → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧
          IsWalkRealized G D Reg m₁ M binOf s (fun e => binOf (t e))} =
        ⋃ ℓ ∈ (Finset.univ.filter (IsWalkRealized G D Reg m₁ M binOf s) : Finset (D_e → Fin m)),
          ⋂ e : D_e, (fun t : D_e → ℝ => t e) ⁻¹' (Set.Icc 0 s ∩ binOf ⁻¹' {ℓ e}) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨htIcc, hreal⟩
        exact ⟨fun e => binOf (t e), hreal, fun e => ⟨htIcc e, rfl⟩⟩
      · rintro ⟨ℓ, hreal, hall⟩
        have hfun : (fun e => binOf (t e)) = ℓ := funext fun e => (hall e).2
        exact ⟨fun e => (hall e).1, hfun ▸ hreal⟩
    rw [hEq]
    refine Finset.measurableSet_biUnion _ fun ℓ _ =>
      MeasurableSet.iInter fun e =>
        (measurableSet_Icc.inter (hbin_meas (measurableSet_singleton _))).preimage (measurable_pi_apply e)
  have hS_sub : {t : D_e → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧
        IsWalkRealized G D Reg m₁ M binOf s (fun e => binOf (t e))} ⊆
      ⋃ ℓ_g ∈ RealizedGood, box ℓ_g := by
    intro t ⟨htIcc, hreal⟩
    let ℓ_g : E_good → Fin m := fun e => binOf (t ⟨e.val, Finset.sdiff_subset e.2⟩)
    refine Set.mem_iUnion₂.mpr ⟨ℓ_g,?_,?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun e => binOf (t e), hreal, fun _ => rfl⟩
    · intro e
      dsimp only [dom]
      split_ifs with he
      · exact htIcc e
      · exact ⟨htIcc e, rfl⟩
  -- Pull `ENNReal.ofReal pre1` out and bound each `box ℓ_g` integral via `lintegral_pi_prod`!
  have hstep2A :
      (∫⁻ t in {t : D_e → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧
            IsWalkRealized G D Reg m₁ M binOf s (fun e => binOf (t e))},
          (∏ e : D_e, k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D_e t)) ≤
      ENNReal.ofReal pre1 * ∑ ℓ_g ∈ RealizedGood, ∫⁻ t in box ℓ_g, F_int t := by
    have h1 : (∫⁻ t in {t : D_e → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧
            IsWalkRealized G D Reg m₁ M binOf s (fun e => binOf (t e))},
          (∏ e : D_e, k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D_e t)) ≤
        ∫⁻ t in {t : D_e → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧
            IsWalkRealized G D Reg m₁ M binOf s (fun e => binOf (t e))},
          ENNReal.ofReal pre1 * F_int t :=
      MeasureTheory.setLIntegral_mono' hS_meas fun t ht => hpt_step1 t ht.1
    have h2 := h1.trans (MeasureTheory.lintegral_mono_set hS_sub)
    have h3 := h2.trans (lintegral_biUnion_finset_le' RealizedGood box _)
    have hF_meas : Measurable F_int :=
      Finset.measurable_prod Finset.univ fun e _ =>
        ((hk e.val).comp (measurable_pi_apply e)).mul
          (ENNReal.measurable_ofReal.comp
            (Real.continuous_sqrt.measurable.comp
              (((measurable_scale U a e.val).comp (measurable_pi_apply e)).mul
                ((measurable_scale U_tilde b e.val).comp (measurable_pi_apply e)))))
    have hpull : (∑ ℓ_g ∈ RealizedGood, ∫⁻ t in box ℓ_g, ENNReal.ofReal pre1 * F_int t) =
        ENNReal.ofReal pre1 * ∑ ℓ_g ∈ RealizedGood, ∫⁻ t in box ℓ_g, F_int t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ_g _ => MeasureTheory.lintegral_const_mul _ hF_meas
    exact h3.trans_eq hpull
  -- Step 2B: Evaluate each `∫⁻ t in box ℓ_g, F_int t` via `lintegral_pi_prod` and bound by `(eq:widthmix)` + `(eq:secant)`
  let W_adj : (Sym2 V → Fin m → ℝ) → Sym2 V → Fin m → ℝ := fun wb e l =>
    wb e l + prevWeight wb e l
  have hbox_eval : ∀ ℓ_g : E_good → Fin m,
      (∫⁻ t in box ℓ_g, F_int t) ≤
        ENNReal.ofReal (
          (C_mix ^ E_exc.card * Real.sqrt ((∏ e ∈ E_exc, w_tot e) * (∏ e ∈ E_exc, w_tilde_tot e))) *
          ((C_sec * A₀ * L_val) ^ E_good.card *
            Real.sqrt ((∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                       (∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))))) := by
    intro ℓ_g
    let f1d : D_e → ℝ → ℝ≥0∞ := fun e x =>
      k e.val x * ENNReal.ofReal (Real.sqrt (scale U a e.val x * scale U_tilde b e.val x))
    have hf1d_meas : ∀ e : D_e, Measurable (f1d e) := fun e =>
      (hk e.val).mul (ENNReal.measurable_ofReal.comp
        (Real.continuous_sqrt.measurable.comp
          ((measurable_scale U a e.val).mul (measurable_scale U_tilde b e.val))))
    have hpi : (∫⁻ t in box ℓ_g, F_int t) = ∏ e : D_e, ∫⁻ x in dom ℓ_g e, f1d e x := by
      rw [← MeasureTheory.lintegral_indicator (hbox_meas ℓ_g)]
      have hind : (box ℓ_g).indicator F_int = fun t => ∏ e : D_e, (dom ℓ_g e).indicator (f1d e) (t e) := by
        ext t
        by_cases ht : t ∈ box ℓ_g
        · rw [Set.indicator_of_mem ht]
          exact Finset.prod_congr rfl fun e _ => (Set.indicator_of_mem (ht e) (f1d e)).symm
        · rw [Set.indicator_of_notMem ht]
          simp only [box, Set.mem_ofPred_eq, not_forall] at ht
          rcases ht with ⟨e₀, he₀⟩
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ e₀) (Set.indicator_of_notMem he₀ _)
      rw [hind, lintegral_pi_prod (fun e => (dom ℓ_g e).indicator (f1d e))
        (fun e => (hf1d_meas e).indicator (hdom_meas ℓ_g e))]
      refine Finset.prod_congr rfl fun e _ => MeasureTheory.lintegral_indicator (hdom_meas ℓ_g e) _
    rw [hpi]
    -- Split `∏ e : D_e` into `∏ e ∈ E_exc` and `∏ e : E_good`
    have hprod_split : (∏ e : D_e, ∫⁻ x in dom ℓ_g e, f1d e x) =
        (∏ e ∈ E_exc, if h : e ∈ D_e then ∫⁻ x in dom ℓ_g ⟨e, h⟩, f1d ⟨e, h⟩ x else 1) *
        (∏ e : E_good, ∫⁻ x in dom ℓ_g ⟨e.val, Finset.sdiff_subset e.2⟩,
          f1d ⟨e.val, Finset.sdiff_subset e.2⟩ x) := by
      let f : Sym2 V → ℝ≥0∞ := fun e => if h : e ∈ D_e then ∫⁻ x in dom ℓ_g ⟨e, h⟩, f1d ⟨e, h⟩ x else 1
      trans ∏ e ∈ D_e, f e
      · rw [← Finset.prod_coe_sort D_e f]
        exact Finset.prod_congr rfl fun e _ => by simp [f,e.2]
      rw [← Finset.prod_sdiff hE_exc_sub, mul_comm]
      congr 1
      · rw [← Finset.prod_coe_sort E_good f]
          
        exact Finset.prod_congr rfl fun e _ => by simp [f,Finset.sdiff_subset e.2]
    rw [hprod_split]
    -- Bound the `E_exc` factor using the geometric mean directly
    have hexc_bd :
        (∏ e ∈ E_exc, if h : e ∈ D_e then ∫⁻ x in dom ℓ_g ⟨e, h⟩, f1d ⟨e, h⟩ x else 1) ≤
        ENNReal.ofReal (C_mix ^ E_exc.card * Real.sqrt ((∏ e ∈ E_exc, w_tot e) * (∏ e ∈ E_exc, w_tilde_tot e))) := by
      have hterm : ∀ e ∈ E_exc,
          (if h : e ∈ D_e then ∫⁻ x in dom ℓ_g ⟨e, h⟩, f1d ⟨e, h⟩ x else 1) ≤
            ENNReal.ofReal (C_mix * Real.sqrt (w_tot e * w_tilde_tot e)) := by
        intro e he
        have heD : e ∈ D_e := hE_exc_sub he
        simp only [heD, ↓reduceDIte, dom, he, f1d]
        exact hwidthmix e he
      calc (∏ e ∈ E_exc, if h : e ∈ D_e then ∫⁻ x in dom ℓ_g ⟨e, h⟩, f1d ⟨e, h⟩ x else 1)
          ≤ ∏ e ∈ E_exc, ENNReal.ofReal (C_mix * Real.sqrt (w_tot e * w_tilde_tot e)) :=
            Finset.prod_le_prod hterm
        _ = ENNReal.ofReal (∏ e ∈ E_exc, (C_mix * Real.sqrt (w_tot e * w_tilde_tot e))) :=
            (ENNReal.ofReal_prod_of_nonneg fun e _ => mul_nonneg hCmix (Real.sqrt_nonneg _)).symm
        _ = ENNReal.ofReal (C_mix ^ E_exc.card * Real.sqrt ((∏ e ∈ E_exc, w_tot e) * (∏ e ∈ E_exc, w_tilde_tot e))) := by
            congr 1
            rw [Finset.prod_mul_distrib, Finset.prod_const]
            congr 1
            rw [← Finset.prod_mul_distrib]
            have hnn : ∀ e ∈ E_exc, 0 ≤ w_tot e * w_tilde_tot e := fun e he =>
              mul_nonneg (hw_tot_nn e ((Set.Finite.mem_toFinset _).mp (hE_exc_sub he)))
                (hwt_tot_nn e ((Set.Finite.mem_toFinset _).mp (hE_exc_sub he)))
            have hsq : (∏ e ∈ E_exc, Real.sqrt (w_tot e * w_tilde_tot e)) ^ 2 =
                ∏ e ∈ E_exc, w_tot e * w_tilde_tot e := by
              rw [← Finset.prod_pow]
              exact Finset.prod_congr rfl fun e he => Real.sq_sqrt (hnn e he)
            rw [← hsq, Real.sqrt_sq (Finset.prod_nonneg fun e _ => Real.sqrt_nonneg _)]
    -- Bound the `E_good` factor via `hsecant` (since `scale = 1` outside `U ∪ Ũ`)
    have hgood_bd :
        (∏ e : E_good, ∫⁻ x in dom ℓ_g ⟨e.val, Finset.sdiff_subset e.2⟩,
            f1d ⟨e.val, Finset.sdiff_subset e.2⟩ x) ≤
        ENNReal.ofReal ((C_sec * A₀ * L_val) ^ E_good.card *
          Real.sqrt ((∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                     (∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e)))) := by
      have hterm : ∀ e : E_good,
          (∫⁻ x in dom ℓ_g ⟨e.val, Finset.sdiff_subset e.2⟩, f1d ⟨e.val, Finset.sdiff_subset e.2⟩ x) ≤
          ENNReal.ofReal (C_sec * A₀ * L_val *
            Real.sqrt (W_adj w_blk e.val (ℓ_g e) * W_adj w_tilde_blk e.val (ℓ_g e))) := by
        intro e
        have hnot : e.val ∉ E_exc := (Finset.mem_sdiff.mp e.2).2
        have hnotU : e.val ∉ U := fun h => hnot (Finset.mem_union_left _ h)
        have hnotUt : e.val ∉ U_tilde := fun h => hnot (Finset.mem_union_right _ h)
        simp only [dom, hnot, ↓reduceDIte, f1d, scale, hnotU, hnotUt, ↓reduceIte, mul_one,
          Real.sqrt_one, ENNReal.ofReal_one]
        exact hsecant e.val e.2 (ℓ_g e)
      calc (∏ e : E_good, _)
          ≤ ∏ e : E_good, ENNReal.ofReal (C_sec * A₀ * L_val *
              Real.sqrt (W_adj w_blk e.val (ℓ_g e) * W_adj w_tilde_blk e.val (ℓ_g e))) :=
            Finset.prod_le_prod fun e _ => hterm e
        _ = ENNReal.ofReal (∏ e : E_good, (C_sec * A₀ * L_val *
              Real.sqrt (W_adj w_blk e.val (ℓ_g e) * W_adj w_tilde_blk e.val (ℓ_g e)))) :=
            (ENNReal.ofReal_prod_of_nonneg fun e _ =>
              mul_nonneg (by positivity) (Real.sqrt_nonneg _)).symm
        _ = ENNReal.ofReal ((C_sec * A₀ * L_val) ^ E_good.card *
              Real.sqrt ((∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                         (∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e)))) := by
            congr 1
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
            congr 1
            rw [← Finset.prod_mul_distrib]
            have hnn : ∀ e : E_good, 0 ≤ W_adj w_blk e.val (ℓ_g e) * W_adj w_tilde_blk e.val (ℓ_g e) :=
              fun e => mul_nonneg (add_nonneg (hw_blk _ _) (prevWeight_nonneg hw_blk _ _))
                (add_nonneg (hwt_blk _ _) (prevWeight_nonneg hwt_blk _ _))
            have hsq : (∏ e : E_good, Real.sqrt (W_adj w_blk e.val (ℓ_g e) * W_adj w_tilde_blk e.val (ℓ_g e))) ^ 2 =
                ∏ e : E_good, W_adj w_blk e.val (ℓ_g e) * W_adj w_tilde_blk e.val (ℓ_g e) := by
              rw [← Finset.prod_pow]
              exact Finset.prod_congr rfl fun e _ => Real.sq_sqrt (hnn e)
            rw [← hsq, Real.sqrt_sq (Finset.prod_nonneg fun e _ => Real.sqrt_nonneg _)]
    refine (mul_le_mul' hexc_bd hgood_bd).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hCmix _) (Real.sqrt_nonneg _))]
  -- Step 2C: Sum over `RealizedGood`, apply Cauchy–Schwarz (`sum_sqrt_mul_le_sqrt_mul_sum`),
  -- apply `expand_shifted_stamps_le` in both copies using `lemma_3_1_walkshape_bounded` + `stampVariation_change_set_le`!
  have hvalid_stamps : ∀ ℓ_g ∈ RealizedGood, ∀ ℓ : D_e → Fin m,
      (∀ e : E_good, ℓ ⟨e.val, Finset.sdiff_subset e.2⟩ = ℓ_g e ∨
        (0 < (ℓ_g e).val ∧ (ℓ ⟨e.val, Finset.sdiff_subset e.2⟩).val + 1 = (ℓ_g e).val)) →
      stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star := by
    intro ℓ_g hlg ℓ hℓ_shift
    rcases (Finset.mem_filter.mp hlg).2 with ⟨ℓ_orig, ⟨l, hl, W, K, u, hW_adm, hKE, hu_simp, hbin_eq⟩, hproj⟩
    -- Build intermediate stamp assignment `ℓ_mid` agreeing with `ℓ` off `E_exc` and with `ℓ_orig` on `E_exc`
    let ℓ_mid : D_e → Fin m := fun e =>
      if e.val ∈ E_exc then ℓ_orig e else ℓ e
    -- Apply `lemma_3_1_walkshape_bounded` to `stampedOfEdgeFun hm D ℓ_mid`!
    have hW_supp : W.support = D := (Finset.mem_filter.mp hW_adm).2.1
    have hW_M : ((edgeFinset (stampedOfEdgeFun hm D ℓ_mid)).filter fun e => e ∈ Reg ∧
        2 ≤ (Finset.univ.filter fun j : Fin l => W.edges j = e).card).card ≤ M := by
      have hEf : edgeFinset (stampedOfEdgeFun hm D ℓ_mid) = D_e := by
        ext e; simp [Section2.mem_edgeFinset, stampedOfEdgeFun, stampedOfFun, D_e]
      rw [hEf]
      exact (Finset.mem_filter.mp hW_adm).2.2.2
    have hW_R : (edgeFinset (stampedOfEdgeFun hm D ℓ_mid)).card + 1 ≤
        (Set.toFinite W.support.verts).toFinset.card + R := by
      have hEf : edgeFinset (stampedOfEdgeFun hm D ℓ_mid) = D_e := by
        ext e; simp [Section2.mem_edgeFinset, stampedOfEdgeFun, stampedOfFun, D_e]
      rw [hEf, hW_supp]; exact hR
    have hW_n : (edgeFinset (stampedOfEdgeFun hm D ℓ_mid)).card ≤ 200 * m := by
      have hEf : edgeFinset (stampedOfEdgeFun hm D ℓ_mid) = D_e := by
        ext e; simp [Section2.mem_edgeFinset, stampedOfEdgeFun, stampedOfFun, D_e]
      rw [hEf]; exact hn
    let kept : Sym2 V → Fin l := fun e => if h : e ∈ D_e then K ⟨e, h⟩ else ⟨0, hl⟩
    have hkept_edge : ∀ e ∈ W.support.edgeSet, W.edges (kept e) = e := by
      intro e he
      have heD : e ∈ D_e := (Set.Finite.mem_toFinset _).mpr (hW_supp ▸ he)
      simp only [kept, heD, ↓reduceDIte]
      exact hKE ⟨e, heD⟩
    let rawStamp : Fin l → Fin m := fun j => binOf (u j)
    have hraw_mono : Monotone rawStamp := fun a b hab =>
      hbin_mono (u a) (u b) (hu_simp.1 a) (hu_simp.1 b) (hu_simp.2.monotone hab)
    have hmid_shift : ∀ e ∈ W.support.edgeSet, ∀ s_e : Fin m,
        (stampedOfEdgeFun hm D ℓ_mid).stamp e = some s_e →
        |((s_e : ℕ) : ℝ) - (rawStamp (kept e) : ℕ)| ≤ 1 := by
      intro e he s_e hst
      have heD_set : e ∈ D.edgeSet := hW_supp ▸ he
      have heD : e ∈ D_e := (Set.Finite.mem_toFinset _).mpr heD_set
      simp only [stampedOfEdgeFun, stampedOfFun, heD_set, ↓reduceIte, Option.some.injEq] at hst
      subst hst
      have hraw_eq : rawStamp (kept e) = ℓ_orig ⟨e, heD⟩ := by
        dsimp only [rawStamp, kept]
        simp only [heD, ↓reduceDIte]
        exact hbin_eq ⟨e, heD⟩
      rw [hraw_eq]
      dsimp only [ℓ_mid]
      by_cases hexc : e ∈ E_exc
      · simp [hexc,heD_set]
      · simp only [hexc, ↓reduceIte]; rw [dite_eq_left (show e ∈ (Set.toFinite D.edgeSet).toFinset from heD)]
        let eg : E_good := ⟨e, Finset.mem_sdiff.mpr ⟨heD, hexc⟩⟩
        have h1 := hproj eg
        have h2 := hℓ_shift eg
        rw [← h1] at h2
        rcases h2 with heq | ⟨_, hpred⟩
        · change ℓ ⟨e,heD⟩ = ℓ_orig ⟨e,heD⟩ at heq; rw [heq]; simp
        · have hcast : ((ℓ ⟨e, heD⟩ : ℕ) : ℝ) + 1 = ((ℓ_orig ⟨e, heD⟩ : ℕ) : ℝ) := by exact_mod_cast hpred
          have hsub : ((ℓ ⟨e, heD⟩ : ℕ) : ℝ) - ((ℓ_orig ⟨e, heD⟩ : ℕ) : ℝ) = -1 := by linarith
          rw [hsub]; norm_num
    have hshape := lemma_3_1_walkshape_bounded hm hl W (stampedOfEdgeFun hm D ℓ_mid)
      hW_supp.symm Reg (hW_supp.symm ▸ hmatch) hW_R hW_M hW_n kept hkept_edge rawStamp
      (Or.inl hraw_mono) hmid_shift
    -- Now perturb `ℓ_mid` to `ℓ` on `E_exc` using `stampVariation_change_set_le`!
    have hpert := stampVariation_change_set_le E_exc
      (stampedOfEdgeFun hm D ℓ) (stampedOfEdgeFun hm D ℓ_mid) rfl fun e hnot => by
        by_cases he : e ∈ D.edgeSet
        · have heD : e ∈ D_e := (Set.Finite.mem_toFinset _).mpr he
          simp [stampedOfEdgeFun, stampedOfFun, he, ℓ_mid, hnot]
        · simp [stampedOfEdgeFun, stampedOfFun, he]
    have hpert_hi := (abs_le.mp hpert).2
    linarith
  -- Apply Cauchy–Schwarz and `expand_shifted_stamps_le` in `ℝ`
  have hreal_sum_bound :
      (∑ ℓ_g ∈ RealizedGood,
        (C_mix ^ E_exc.card * Real.sqrt ((∏ e ∈ E_exc, w_tot e) * (∏ e ∈ E_exc, w_tilde_tot e))) *
        ((C_sec * A₀ * L_val) ^ E_good.card *
          Real.sqrt ((∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                     (∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))))) ≤
      (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ E_exc.card *
      (2 * C_sec * A₀ * L_val) ^ D_e.card *
      Real.sqrt ((∑ ℓ ∈ (Finset.univ.filter fun ℓ : D_e → Fin m =>
                    stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star),
                    ∏ e : D_e, w_blk e.val (ℓ e)) *
                 (∑ ℓ ∈ (Finset.univ.filter fun ℓ : D_e → Fin m =>
                    stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star),
                    ∏ e : D_e, w_tilde_blk e.val (ℓ e))) := by
    set S_exc1 : ℝ := ∏ e ∈ E_exc, w_tot e
    set S_exc2 : ℝ := ∏ e ∈ E_exc, w_tilde_tot e
    have hSe1 : 0 ≤ S_exc1 := Finset.prod_nonneg fun e he => hw_tot_nn e ((Set.Finite.mem_toFinset _).mp (hE_exc_sub he))
    have hSe2 : 0 ≤ S_exc2 := Finset.prod_nonneg fun e he => hwt_tot_nn e ((Set.Finite.mem_toFinset _).mp (hE_exc_sub he))
    have hfact : (∑ ℓ_g ∈ RealizedGood,
        (C_mix ^ E_exc.card * Real.sqrt (S_exc1 * S_exc2)) *
        ((C_sec * A₀ * L_val) ^ E_good.card *
          Real.sqrt ((∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                     (∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))))) =
        C_mix ^ E_exc.card * (C_sec * A₀ * L_val) ^ E_good.card * Real.sqrt (S_exc1 * S_exc2) *
        ∑ ℓ_g ∈ RealizedGood,
          Real.sqrt ((∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                     (∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ_g _ => by ring
    rw [hfact]
    -- Cauchy–Schwarz via `sum_sqrt_mul_le_sqrt_mul_sum`
    have hcs := sum_sqrt_mul_le_sqrt_mul_sum RealizedGood
      (fun ℓ_g => ∏ e : E_good, W_adj w_blk e.val (ℓ_g e))
      (fun ℓ_g => ∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))
      (fun ℓ_g _ => Finset.prod_nonneg fun e _ => add_nonneg (hw_blk _ _) (prevWeight_nonneg hw_blk _ _))
      (fun ℓ_g _ => Finset.prod_nonneg fun e _ => add_nonneg (hwt_blk _ _) (prevWeight_nonneg hwt_blk _ _))
    -- Apply `expand_shifted_stamps_le` to both copies!
    have hexp1 := expand_shifted_stamps_le hm D E_exc hE_exc_sub RealizedGood w_blk hw_blk C_star hvalid_stamps
    have hexp2 := expand_shifted_stamps_le hm D E_exc hE_exc_sub RealizedGood w_tilde_blk hwt_blk C_star hvalid_stamps
    have hSg1_nn : 0 ≤ ∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_blk e.val (ℓ_g e) :=
      Finset.sum_nonneg fun ℓ_g _ => Finset.prod_nonneg fun e _ =>
        add_nonneg (hw_blk _ _) (prevWeight_nonneg hw_blk _ _)
    have hSg2_nn : 0 ≤ ∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e) :=
      Finset.sum_nonneg fun ℓ_g _ => Finset.prod_nonneg fun e _ =>
        add_nonneg (hwt_blk _ _) (prevWeight_nonneg hwt_blk _ _)
    set Z1 : ℝ := ∑ ℓ ∈ (Finset.univ.filter fun ℓ : D_e → Fin m =>
      stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star), ∏ e : D_e, w_blk e.val (ℓ e)
    set Z2 : ℝ := ∑ ℓ ∈ (Finset.univ.filter fun ℓ : D_e → Fin m =>
      stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star), ∏ e : D_e, w_tilde_blk e.val (ℓ e)
    have hsqrt_comb :
        Real.sqrt (S_exc1 * S_exc2) *
          Real.sqrt ((∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                     (∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))) ≤
        (2 : ℝ) ^ D_e.card * Real.sqrt (Z1 * Z2) := by
      rw [← Real.sqrt_mul (mul_nonneg hSe1 hSe2)]
      have hprod_le :
          (S_exc1 * S_exc2) *
            ((∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
             (∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))) ≤
          ((2 : ℝ) ^ D_e.card) ^ 2 * (Z1 * Z2) := by
        have hm := mul_le_mul hexp1 hexp2 (mul_nonneg hSe2 hSg2_nn) (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun ℓ _ => Finset.prod_nonneg fun e _ => hw_blk e.val (ℓ e)))
        have hl : (S_exc1 * ∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
            (S_exc2 * ∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e)) =
            (S_exc1 * S_exc2) *
            ((∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
             (∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))) := by ring
        have hr : ((2 : ℝ) ^ D_e.card * Z1) * ((2 : ℝ) ^ D_e.card * Z2) =
            ((2 : ℝ) ^ D_e.card) ^ 2 * (Z1 * Z2) := by ring
        linarith
      refine (Real.sqrt_le_sqrt hprod_le).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    -- Adjust `(C_sec * A₀ * L_val) ^ E_good.card ≤ (max 1 (C_sec * A₀ * L_val)⁻¹)^E_exc.card * (C_sec * A₀ * L_val)^D_e.card`
    have hpow_adj :
        C_mix ^ E_exc.card * (C_sec * A₀ * L_val) ^ E_good.card * (2 : ℝ) ^ D_e.card ≤
        (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ E_exc.card * (2 * C_sec * A₀ * L_val) ^ D_e.card := by
      have hpos : 0 < C_sec * A₀ * L_val := by positivity
      have hcard_eq : E_good.card + E_exc.card = D_e.card := Finset.card_sdiff_add_card_eq_card hE_exc_sub
      have hpow_split : (C_sec * A₀ * L_val) ^ E_good.card =
          ((C_sec * A₀ * L_val)⁻¹) ^ E_exc.card * (C_sec * A₀ * L_val) ^ D_e.card := by
        rw [← hcard_eq, pow_add, mul_comm (_ ^ E_good.card), ← mul_assoc,
          ← mul_pow, inv_mul_cancel₀ hpos.ne', one_pow, one_mul]
      have hle_max : ((C_sec * A₀ * L_val)⁻¹) ^ E_exc.card ≤ (max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ E_exc.card :=
        pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
      rw [hpow_split, show 2 * C_sec * A₀ * L_val = 2 * (C_sec * A₀ * L_val) by ring, mul_pow, mul_pow]
      have h1 := mul_le_mul_of_nonneg_left hle_max (pow_nonneg hCmix E_exc.card)
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (pow_nonneg hpos.le D_e.card) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ D_e.card))
      convert h2 using 1 <;> ring
    have hstepA :
        C_mix ^ E_exc.card * (C_sec * A₀ * L_val) ^ E_good.card * Real.sqrt (S_exc1 * S_exc2) *
          (∑ ℓ_g ∈ RealizedGood,
            Real.sqrt ((∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                       (∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e)))) ≤
        C_mix ^ E_exc.card * (C_sec * A₀ * L_val) ^ E_good.card * ((2 : ℝ) ^ D_e.card * Real.sqrt (Z1 * Z2)) := by
      have h1 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ C_mix ^ E_exc.card * (C_sec * A₀ * L_val) ^ E_good.card * Real.sqrt (S_exc1 * S_exc2))
      have h2 := mul_le_mul_of_nonneg_left hsqrt_comb (by positivity : 0 ≤ C_mix ^ E_exc.card * (C_sec * A₀ * L_val) ^ E_good.card)
      linarith
    have hstepB := mul_le_mul_of_nonneg_right hpow_adj (Real.sqrt_nonneg (Z1 * Z2))
    linarith
  -- Assemble the `ℝ≥0∞` bound!
  have hsum_enn : (∑ ℓ_g ∈ RealizedGood, ∫⁻ t in box ℓ_g, F_int t) ≤
      ENNReal.ofReal (
        (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ E_exc.card *
        (2 * C_sec * A₀ * L_val) ^ D_e.card *
        Real.sqrt ((∑ ℓ ∈ (Finset.univ.filter fun ℓ : D_e → Fin m =>
                      stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star),
                      ∏ e : D_e, w_blk e.val (ℓ e)) *
                   (∑ ℓ ∈ (Finset.univ.filter fun ℓ : D_e → Fin m =>
                      stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star),
                      ∏ e : D_e, w_tilde_blk e.val (ℓ e)))) := by
    calc (∑ ℓ_g ∈ RealizedGood, ∫⁻ t in box ℓ_g, F_int t)
        ≤ ∑ ℓ_g ∈ RealizedGood, ENNReal.ofReal (
            (C_mix ^ E_exc.card * Real.sqrt ((∏ e ∈ E_exc, w_tot e) * (∏ e ∈ E_exc, w_tilde_tot e))) *
            ((C_sec * A₀ * L_val) ^ E_good.card *
              Real.sqrt ((∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                         (∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))))) :=
          Finset.sum_le_sum fun ℓ_g _ => hbox_eval ℓ_g
      _ = ENNReal.ofReal (∑ ℓ_g ∈ RealizedGood,
            (C_mix ^ E_exc.card * Real.sqrt ((∏ e ∈ E_exc, w_tot e) * (∏ e ∈ E_exc, w_tilde_tot e))) *
            ((C_sec * A₀ * L_val) ^ E_good.card *
              Real.sqrt ((∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                         (∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))))) :=
          (ENNReal.ofReal_sum_of_nonneg fun ℓ_g _ => by positivity).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal_sum_bound
  refine hstep2A.trans ((mul_le_mul' le_rfl hsum_enn).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hpre1_nn]
  congr 1
  -- Merge `b_prod = √(b(D) b̃(D))` with `√(Z1 * Z2)` into `√(supportF ... * supportF ...)`!
  unfold supportF
  set Z1 : ℝ := ∑ ℓ ∈ (Finset.univ.filter fun ℓ : D_e → Fin m =>
      stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star), ∏ e : D_e, w_blk e.val (ℓ e)
  set Z2 : ℝ := ∑ ℓ ∈ (Finset.univ.filter fun ℓ : D_e → Fin m =>
      stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star), ∏ e : D_e, w_tilde_blk e.val (ℓ e)
  have hmerge :
      b_prod * Real.sqrt (Z1 * Z2) =
      Real.sqrt (capFactor M_cap w_tot D * Z1 * (capFactor M_cap w_tilde_tot D * Z2)) := by
    dsimp only [b_prod]
    rw [← Real.sqrt_mul (mul_nonneg (capFactor_pos M_cap w_tot D).le (capFactor_pos M_cap w_tilde_tot D).le)]
    congr 1; ring
  calc pre1 * ((C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ E_exc.card *
          (2 * C_sec * A₀ * L_val) ^ D_e.card * Real.sqrt (Z1 * Z2))
      = (max 1 T) ^ R * walkLn R D_e.card T *
          (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ E_exc.card *
          (2 * C_sec * A₀ * L_val) ^ D_e.card * (b_prod * Real.sqrt (Z1 * Z2)) := by
        dsimp only [pre1]; ring
    _ = _ := by rw [hmerge]

end
end CoulombR12.Repetition

