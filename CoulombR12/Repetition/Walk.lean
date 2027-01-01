import CoulombR12.Repetition.Sum
import CoulombR12.Repetition.Kept

/-! R12 walk integral on a connected support with multicentre repeat estimates. Uses ATG's kept-time and graph lemmas. -/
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

theorem walk_integral
    {m R M m₁ k' : ℕ} (hm : 0 < m)
    (D : G.Subgraph) (hD_ne : (Set.toFinite D.edgeSet).toFinset.Nonempty)
    (Reg : Set (Sym2 V))
    (hmatch : IsMatching (fun e₁ e₂ : Sym2 V => e₁ ≠ e₂ ∧ ∃ v : V, v ∈ e₁ ∧ v ∈ e₂)
      (D.edgeSet \ Reg))
    (hR : (Set.toFinite D.edgeSet).toFinset.card + 1 ≤ (Set.toFinite D.verts).toFinset.card + R)
    (hn : (Set.toFinite D.edgeSet).toFinset.card ≤ 200 * m)
    {M_cap s T N σ₀ A₀ L_val C_mom C_mix C_sec C_star : ℝ}
    (hM : 1 ≤ M_cap) (hs0 : 0 ≤ s) (hsT : s ≤ T)
    (hN : 1 ≤ N) (hσ₀ : 0 ≤ σ₀)
    (hA₀ : 0 < A₀) (hL : 0 < L_val) (hCmom : 0 ≤ C_mom) (hCmix : 0 ≤ C_mix) (hCsec : 0 < C_sec)
    (k : Sym2 V → ℝ → ℝ≥0∞) (hk : ∀ e, Measurable (k e))
    (c : Cells (Sym2 V) J)
    -- Moment bounds `z_e * m_e ≤ C_mom` (with `z_e = N^{σ₀}` on `Reg`, `1` elsewhere)
    (hmom_reg : ∀ e ∈ (Set.toFinite D.edgeSet).toFinset, e ∈ Reg →
      ENNReal.ofReal (N ^ σ₀) * extraMoment k c s e ≤ ENNReal.ofReal C_mom)
    (hmom_nonreg : ∀ e ∈ (Set.toFinite D.edgeSet).toFinset, e ∉ Reg →
      extraMoment k c s e ≤ ENNReal.ofReal C_mom)
    (binOf : ℝ → Fin m) (hbin_meas : Measurable binOf)
    (hbin_mono : ∀ x y, x ∈ Set.Icc 0 s → y ∈ Set.Icc 0 s → x ≤ y → binOf x ≤ binOf y)
    (w_blk w_tilde_blk : Sym2 V → Fin m → ℝ)
    (hw_blk : ∀ e l, 0 ≤ w_blk e l) (hwt_blk : ∀ e l, 0 ≤ w_tilde_blk e l)
    (U U_tilde : Finset (Sym2 V))
    (hU_sub : U ⊆ (Set.toFinite D.edgeSet).toFinset)
    (hUt_sub : U_tilde ⊆ (Set.toFinite D.edgeSet).toFinset)
    (hU_card : (U ∪ U_tilde).card ≤ 2 * R * k')
    (hCstar : 409 + 144 * (R : ℝ) + 8 * (M : ℝ) + 4 * (R : ℝ) * (k' : ℝ) ≤ C_star)
    (a b : Multiplier V)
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
    (hwidthmix : ∀ e ∈ U ∪ U_tilde,
      (∫⁻ x in Set.Icc 0 s, adjusted c k e x * ENNReal.ofReal
          (Real.sqrt (scale U a e x * scale U_tilde b e x))) ≤
        ENNReal.ofReal (C_mix * Real.sqrt ((∑ l : Fin m, w_blk e l) * (∑ l : Fin m, w_tilde_blk e l))))
    (hsecant : ∀ e ∈ (Set.toFinite D.edgeSet).toFinset \ (U ∪ U_tilde), ∀ l : Fin m,
      (∫⁻ x in Set.Icc 0 s ∩ binOf ⁻¹' {l}, adjusted c k e x) ≤
        ENNReal.ofReal (C_sec * A₀ * L_val *
          Real.sqrt ((w_blk e l + prevWeight w_blk e l) *
                     (w_tilde_blk e l + prevWeight w_tilde_blk e l)))) :
    let D_e := (Set.toFinite D.edgeSet).toFinset
    let w_tot := fun e => ∑ l : Fin m, w_blk e l
    let w_tilde_tot := fun e => ∑ l : Fin m, w_tilde_blk e l
    (∑' l : ℕ, ∑ W ∈ AdmissibleWalks G D Reg m₁ M l, walkWeight k s W) ≤
      ENNReal.ofReal (
        (2 * (max 1 T) ^ R * (max 1 (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹))) ^ (2 * R * k')) *
        ((4 * Real.exp (4 * C_mom) * C_sec) * A₀ * L_val) ^ D_e.card *
        walkLn R D_e.card T *
        ((N ^ σ₀)⁻¹) ^ m₁ *
        Real.sqrt (supportF hm D (capFactor M_cap w_tot D) w_blk C_star *
                   supportF hm D (capFactor M_cap w_tilde_tot D) w_tilde_blk C_star)) := by
  intro D_e w_tot w_tilde_tot
  let AllowedE : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop :=
    fun {l} E => ∃ W : ForceWalk G l, W.edges = E ∧ W.support = D
  let AllowedR : (D_e → ℕ) → Prop := fun r =>
    m₁ ≤ (Finset.univ.filter fun e : D_e => e.val ∈ Reg ∧ 1 ≤ r e).card ∧
    (Finset.univ.filter fun e : D_e => e.val ∈ Reg ∧ 1 ≤ r e).card ≤ M
  -- Step A: Bound the walk sum by `∑'_r fixedRepWeightedSum`
  have hstepA := sum_admissibleWalks_le_tsum_fixedRepWeightedSum D hD_ne Reg m₁ M k s
  -- Step B: Apply `summation` with `z_reg = ENNReal.ofReal (N ^ σ₀)`
  have hNσ_ge1 : (1 : ℝ) ≤ N ^ σ₀ := Real.one_le_rpow hN hσ₀
  have hNσ_pos : (0 : ℝ) < N ^ σ₀ := lt_of_lt_of_le zero_lt_one hNσ_ge1
  let z_reg : ℝ≥0∞ := ENNReal.ofReal (N ^ σ₀)
  have hz_ge1 : 1 ≤ z_reg := by simpa [z_reg] using ENNReal.ofReal_le_ofReal hNσ_ge1
  have hz_ne_top : z_reg ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm_ne_top : ∀ e ∈ D_e, extraMoment k c s e ≠ ⊤ := by
    intro e he
    by_cases hreg : e ∈ Reg
    · have h1 := hmom_reg e he hreg
      intro htop
      rw [htop, ENNReal.mul_top (ne_of_gt (lt_of_lt_of_le zero_lt_one hz_ge1))] at h1
      exact ENNReal.ofReal_ne_top (top_le_iff.mp h1)
    · have h1 := hmom_nonreg e he hreg
      intro htop
      rw [htop] at h1
      exact ENNReal.ofReal_ne_top (top_le_iff.mp h1)
  let P : (D_e → ℝ) → Prop := fun t => IsWalkRealized G D Reg m₁ M binOf s (fun e => binOf (t e))
  have hP_meas : MeasurableSet {t : D_e → ℝ | P t} := by
    have hEq : {t : D_e → ℝ | P t} =
        ⋃ ℓ ∈ (Finset.univ.filter (IsWalkRealized G D Reg m₁ M binOf s) : Finset (D_e → Fin m)),
          ⋂ e : D_e, (fun t : D_e → ℝ => t e) ⁻¹' (binOf ⁻¹' {ℓ e}) := by
      ext t
      simp only [P, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hreal; exact ⟨fun e => binOf (t e), hreal, fun _ => rfl⟩
      · rintro ⟨ℓ, hreal, hall⟩
        have hfun : (fun e => binOf (t e)) = ℓ := funext hall
        exact hfun ▸ hreal
    rw [hEq]
    refine Finset.measurableSet_biUnion _ fun ℓ _ =>
      MeasurableSet.iInter fun e =>
        (hbin_meas (measurableSet_singleton _)).preimage (measurable_pi_apply e)
  have hP_real : ∀ (r : D_e → ℕ) (E : Fin (D_e.card + ∑ e : D_e, r e) → Sym2 V)
      (K : D_e → Fin (D_e.card + ∑ e : D_e, r e)),
      AllowedR r → AllowedE E → IsValidRepConfig D_e r (D_e.card + ∑ e : D_e, r e) E K →
      ∀ t ∈ strictOrderedSimplex s (D_e.card + ∑ e : D_e, r e),
        t ∈ nearRegion D_e c.pivot E K → P (t ∘ K) := by
    intro r E K hr ⟨W, hWE, hWsupp⟩ hvalid t ht _
    let l := D_e.card + ∑ e : D_e, r e
    have hl_pos : 0 < l := by
      have : 0 < D_e.card := Finset.card_pos.mpr hD_ne
      omega
    have hreg_eq : (D_e.filter fun e => e ∈ Reg ∧
        2 ≤ (Finset.univ.filter fun j : Fin l => W.edges j = e).card).card =
        (Finset.univ.filter fun e : D_e => e.val ∈ Reg ∧ 1 ≤ r e).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      congr 1; ext e
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨heD, hreg, h2⟩
        refine ⟨⟨e, heD⟩, ⟨hreg, ?_⟩, rfl⟩
        have hcard_r := hvalid.2.2 ⟨e, heD⟩
        have hK_eq : W.edges (K ⟨e, heD⟩) = e := by rw [hWE]; exact hvalid.2.1 ⟨e, heD⟩
        have herase : (Finset.univ.filter fun j : Fin l => E j = e ∧ j ≠ K ⟨e, heD⟩) =
            (Finset.univ.filter fun j : Fin l => W.edges j = e).erase (K ⟨e, heD⟩) := by
          ext j; simp [hWE, and_comm]
        have memK : K ⟨e,heD⟩ ∈ (Finset.univ.filter fun j : Fin l => W.edges j = e) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hK_eq⟩
        rw [herase,Finset.card_erase_of_mem memK] at hcard_r
        omega
      · rintro ⟨⟨e', he'⟩, ⟨hreg, h1⟩, rfl⟩
        refine ⟨he', hreg, ?_⟩
        have hcard_r := hvalid.2.2 ⟨e', he'⟩
        have hK_eq : W.edges (K ⟨e', he'⟩) = e' := by rw [hWE]; exact hvalid.2.1 ⟨e', he'⟩
        have herase : (Finset.univ.filter fun j : Fin l => E j = e' ∧ j ≠ K ⟨e', he'⟩) =
            (Finset.univ.filter fun j : Fin l => W.edges j = e').erase (K ⟨e', he'⟩) := by
          ext j; simp [hWE, and_comm]
        have memK : K ⟨e',he'⟩ ∈ (Finset.univ.filter fun j : Fin l => W.edges j = e') := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hK_eq⟩
        rw [herase,Finset.card_erase_of_mem memK] at hcard_r
        change 2 ≤ (Finset.univ.filter fun j : Fin l => W.edges j = e').card
        omega
    have hW_adm : W ∈ AdmissibleWalks G D Reg m₁ M l :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWsupp, by rw [hreg_eq]; exact hr⟩
    exact ⟨l, hl_pos, W, K, t, hW_adm, fun e => by rw [hWE]; exact hvalid.2.1 e, ht, fun _ => rfl⟩
  have hstepB := summation D_e Reg m₁ AllowedE AllowedR (fun r hr => hr.1)
    k hk c s z_reg hz_ge1 hz_ne_top hm_ne_top P hP_meas hP_real
  -- Step C: Bound the exponential product via `extra_occurrences_exp_bound` (`Words.lean`)!
  have hexp_bd :
      (∏ e ∈ D_e, ENNReal.ofReal (Real.exp (4 * ((if e ∈ Reg then z_reg else 1) * extraMoment k c s e).toReal))) ≤
      ENNReal.ofReal ((Real.exp (4 * C_mom)) ^ D_e.card) := by
    have hzm : ∀ e ∈ D_e, ((if e ∈ Reg then z_reg else 1) * extraMoment k c s e).toReal ≤ C_mom := by
      intro e he
      have hle : (if e ∈ Reg then z_reg else 1) * extraMoment k c s e ≤ ENNReal.ofReal C_mom := by
        by_cases hreg : e ∈ Reg
        · simp only [hreg, ↓reduceIte]; exact hmom_reg e he hreg
        · simp only [hreg, ↓reduceIte, one_mul]; exact hmom_nonreg e he hreg
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal hCmom] at this
    rw [← ENNReal.ofReal_prod_of_nonneg fun e _ => (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := extra_occurrences_exp_bound D_e (fun _ => (1 : ℝ))
      (fun e => ((if e ∈ Reg then z_reg else 1) * extraMoment k c s e).toReal)
      (fun e he => by simpa using hzm e he)
    simpa using h1
  -- Step D: Bound the kept-time integral via `geometric`!
  have hCstar' : 409 + 144 * (R : ℝ) + 8 * (M : ℝ) + 2 * ((U ∪ U_tilde).card : ℝ) ≤ C_star := by
    have hcard_r : ((U ∪ U_tilde).card : ℝ) ≤ 2 * (R : ℝ) * (k' : ℝ) := by exact_mod_cast hU_card
    linarith
  have hstepD := geometric (m₁:=m₁) hm D Reg hmatch hR hn hM hs0 hsT hA₀ hL hCmix hCsec
    (adjusted c k) (adjusted_meas c hk) binOf hbin_meas hbin_mono w_blk w_tilde_blk hw_blk hwt_blk U U_tilde hU_sub hUt_sub
    hCstar' a b hrx1 hrx2 hwidthmix hsecant
  -- Combine Steps A, B, C, D and simplify the real prefactors!
  have hz_inv : (z_reg⁻¹) ^ m₁ = ENNReal.ofReal (((N ^ σ₀)⁻¹) ^ m₁) := by
    rw [ENNReal.ofReal_pow (inv_nonneg.mpr hNσ_pos.le), ← ENNReal.ofReal_inv_of_pos hNσ_pos]
  have hpow2_eq : (2 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ D_e.card = ENNReal.ofReal (2 * (2 : ℝ) ^ D_e.card) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hcomb_enn :
      (2 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ D_e.card *
        (∏ e ∈ D_e, ENNReal.ofReal (Real.exp (4 * ((if e ∈ Reg then z_reg else 1) * extraMoment k c s e).toReal))) *
        (z_reg⁻¹) ^ m₁ *
        (∫⁻ t in {t : D_e → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧ P t},
          (∏ e : D_e, adjusted c k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D_e t)) ≤
      ENNReal.ofReal (
        (2 * (2 : ℝ) ^ D_e.card) *
        ((Real.exp (4 * C_mom)) ^ D_e.card) *
        (((N ^ σ₀)⁻¹) ^ m₁) *
        ((max 1 T) ^ R * walkLn R D_e.card T *
          (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ (U ∪ U_tilde).card *
          (2 * C_sec * A₀ * L_val) ^ D_e.card *
          Real.sqrt (supportF hm D (capFactor M_cap w_tot D) w_blk C_star *
                     supportF hm D (capFactor M_cap w_tilde_tot D) w_tilde_blk C_star))) := by
    refine (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hexp_bd) le_rfl) hstepD).trans_eq ?_
    rw [hpow2_eq, hz_inv,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  refine (hstepA.trans hstepB).trans (hcomb_enn.trans (ENNReal.ofReal_le_ofReal ?_))
  -- Final real algebraic inequality: `(C_mix * max 1 ...) ^ |U ∪ Ũ| ≤ (max 1 (...)) ^ (2 R k')`
  -- and `2^n * exp(4 C_mom)^n * (2 C_sec A₀ L)^n = ((4 exp(4 C_mom) C_sec) A₀ L)^n`!
  have hT0 : 0 ≤ T := hs0.trans hsT
  have hexc_pow :
      (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ (U ∪ U_tilde).card ≤
      (max 1 (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹))) ^ (2 * R * k') := by
    have hbase : C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹) ≤
        max 1 (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) := le_max_right _ _
    have hnn : 0 ≤ C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹) :=
      mul_nonneg hCmix (le_trans zero_le_one (le_max_left _ _))
    calc (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ (U ∪ U_tilde).card
        ≤ (max 1 (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹))) ^ (U ∪ U_tilde).card :=
          pow_le_pow_left₀ hnn hbase _
      _ ≤ (max 1 (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹))) ^ (2 * R * k') :=
          pow_le_pow_right₀ (le_max_left _ _) hU_card
  have hpow_base :
      (2 : ℝ) ^ D_e.card * (Real.exp (4 * C_mom)) ^ D_e.card * (2 * C_sec * A₀ * L_val) ^ D_e.card =
      ((4 * Real.exp (4 * C_mom) * C_sec) * A₀ * L_val) ^ D_e.card := by
    rw [← mul_pow, ← mul_pow]
    congr 1; ring
  have hLn_nn : 0 ≤ walkLn R D_e.card T := walkLn_nonneg R D_e.card hT0
  have hrem_nn : 0 ≤ 2 * (max 1 T) ^ R *
      ((4 * Real.exp (4 * C_mom) * C_sec) * A₀ * L_val) ^ D_e.card *
      walkLn R D_e.card T * ((N ^ σ₀)⁻¹) ^ m₁ *
      Real.sqrt (supportF hm D (capFactor M_cap w_tot D) w_blk C_star *
                 supportF hm D (capFactor M_cap w_tilde_tot D) w_tilde_blk C_star) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_left hexc_pow hrem_nn
  have hlhs_rew :
      (2 * (2 : ℝ) ^ D_e.card) *
        ((Real.exp (4 * C_mom)) ^ D_e.card) *
        (((N ^ σ₀)⁻¹) ^ m₁) *
        ((max 1 T) ^ R * walkLn R D_e.card T *
          (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ (U ∪ U_tilde).card *
          (2 * C_sec * A₀ * L_val) ^ D_e.card *
          Real.sqrt (supportF hm D (capFactor M_cap w_tot D) w_blk C_star *
                     supportF hm D (capFactor M_cap w_tilde_tot D) w_tilde_blk C_star)) =
      (2 * (max 1 T) ^ R *
        ((4 * Real.exp (4 * C_mom) * C_sec) * A₀ * L_val) ^ D_e.card *
        walkLn R D_e.card T * ((N ^ σ₀)⁻¹) ^ m₁ *
        Real.sqrt (supportF hm D (capFactor M_cap w_tot D) w_blk C_star *
                   supportF hm D (capFactor M_cap w_tilde_tot D) w_tilde_blk C_star)) *
        (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ (U ∪ U_tilde).card := by
    rw [← hpow_base]; ring
  rw [hlhs_rew]
  linarith [show (2 * (max 1 T) ^ R *
      ((4 * Real.exp (4 * C_mom) * C_sec) * A₀ * L_val) ^ D_e.card *
      walkLn R D_e.card T * ((N ^ σ₀)⁻¹) ^ m₁ *
      Real.sqrt (supportF hm D (capFactor M_cap w_tot D) w_blk C_star *
                 supportF hm D (capFactor M_cap w_tilde_tot D) w_tilde_blk C_star)) *
      (max 1 (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹))) ^ (2 * R * k') =
      (2 * (max 1 T) ^ R * (max 1 (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹))) ^ (2 * R * k')) *
      ((4 * Real.exp (4 * C_mom) * C_sec) * A₀ * L_val) ^ D_e.card *
      walkLn R D_e.card T * ((N ^ σ₀)⁻¹) ^ m₁ *
      Real.sqrt (supportF hm D (capFactor M_cap w_tot D) w_blk C_star *
                 supportF hm D (capFactor M_cap w_tilde_tot D) w_tilde_blk C_star) by ring]

end
end CoulombR12.Repetition


