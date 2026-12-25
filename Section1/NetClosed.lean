import CoulombR3.Section1.NetCorollary
open Set MeasureTheory Filter
open scoped BigOperators Classical
namespace CoulombR3.Section1
set_option maxHeartbeats 900000 in
theorem zero_all {k : ℕ} (E : ℝ → R3 → R3) (L₀ C₀ Emax : ℝ) (hc : 0 < C₀) {N b : ℝ}
    (hN : 1 ≤ N) (hb₀ : N⁻¹ ≤ b) :
    ∃ (M : ℕ) (reps : Fin M → TestGroup k),
      (M : ℝ) ≤ (2:ℝ)^(k*k) * ((2 * C₀ + 3) * N) ^ (6 * k) ∧
      (∀ r, IsNetGroup E L₀ C₀ Emax b N 0 (reps r).cls (reps r)) ∧
      ∀ TG, IsNetGroup E L₀ C₀ Emax b N 0 TG.cls TG →
        ∃ r, (∀ i j, (reps r).cls i = (reps r).cls j ↔ TG.cls i = TG.cls j) ∧ (∀ i, ‖TG.x i 0 - (reps r).x i 0‖ ≤ 3 * b) ∧
          (∀ i, ‖TG.v i 0 - (reps r).v i 0‖ ≤ 3 * b) := by
  classical
  have hNpos : 0 < N := by linarith
  have hb : 0 < b := lt_of_lt_of_le (inv_pos.mpr hNpos) hb₀
  obtain ⟨T, hTcard, hTcov⟩ := exists_boxCell_finset (D := C₀) hb (by linarith [hc])
    (fun _ : Fin k × Fin 3 => (0 : ℝ))
  let Good := fun TG : TestGroup k =>
    IsNetGroup E L₀ C₀ Emax b N 0 TG.cls TG
  let code := fun TG : TestGroup k => (posGrid b (fun i => TG.x i 0), velGrid b (fun i => TG.v i 0))
  let part := fun TG : TestGroup k => fun ij : Fin k × Fin k => decide (TG.cls ij.1 = TG.cls ij.2)
  let full := fun TG => (part TG,code TG)
  let U := (Finset.univ : Finset (Fin k × Fin k → Bool))
  let codes := (U ×ˢ (T ×ˢ T)).filter (fun c => ∃ TG, Good TG ∧ full TG = c)
  let pick : codes → TestGroup k := fun c => Classical.choose (Finset.mem_filter.mp c.2).2
  have hpick (c : codes) : Good (pick c) ∧ full (pick c) = c.1 :=
    Classical.choose_spec (Finset.mem_filter.mp c.2).2
  let e : codes ≃ Fin codes.card := codes.equivFin
  refine ⟨codes.card, fun r => pick (e.symm r), ?_, fun r => (hpick (e.symm r)).1, ?_⟩
  · have hTcard' : (T.card : ℝ) ≤ ((2 * C₀ + 3) * N) ^ (3 * k) := by
      have hn : ((⌊2 * C₀ / b⌋₊ + 3 : ℕ) : ℝ) ≤ (2 * C₀ + 3) * N := by
        have hC : 0 ≤ C₀ := by linarith [hc]
        have hbN : 1 / b ≤ N := by
          simpa only [one_div, inv_inv] using inv_anti₀ (inv_pos.mpr hNpos) hb₀
        have hscale : 2 * C₀ / b ≤ 2 * C₀ * N := by
          rw [show 2 * C₀ / b = (2 * C₀) * (1 / b) by ring]
          exact mul_le_mul_of_nonneg_left hbN (by positivity)
        push_cast
        linarith [Nat.floor_le (show 0 ≤ 2 * C₀ / b by positivity)]
      have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ((⌊2 * C₀ / b⌋₊ + 3 : ℕ) : ℝ))
        hn (Fintype.card (Fin k × Fin 3))
      have hcast : (T.card : ℝ) ≤ (((⌊2 * C₀ / b⌋₊ + 3 : ℕ) : ℝ)) ^
          Fintype.card (Fin k × Fin 3) := by exact_mod_cast hTcard
      simpa [Fintype.card_prod, Nat.mul_comm] using hcast.trans h
    have hcodes : codes.card ≤ U.card * (T.card * T.card) := by
      simpa [codes, Finset.card_product] using Finset.card_filter_le (U ×ˢ (T ×ˢ T))
        (fun c => ∃ TG, Good TG ∧ full TG = c)
    have hmul := mul_le_mul hTcard' hTcard' (by positivity)
      (pow_nonneg (by nlinarith [hc]) _)
    have hu : U.card = 2^(k*k) := by simp [U]
    rw [hu] at hcodes
    refine (by exact_mod_cast hcodes : (codes.card : ℝ) ≤ 2^(k*k)*((T.card : ℝ)*T.card)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [← pow_add, show 3 * k + 3 * k = 6 * k by omega] using hmul
  · intro TG hTG
    have hC : TG.C₀ = C₀ := hTG.2.2.2.1
    have hx (i : Fin k) : ‖TG.x i 0‖ ≤ C₀ := by
      have h := TG.hinit_xv i
      rw [hC] at h
      linarith [norm_nonneg (TG.v i 0)]
    have hv (i : Fin k) : ‖TG.v i 0‖ ≤ C₀ := by
      have h := TG.hinit_xv i
      rw [hC] at h
      linarith [norm_nonneg (TG.x i 0)]
    have hcod : full TG ∈ codes := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩, ⟨TG, hTG, rfl⟩⟩
      · exact hTcov _ fun q => by simpa using (abs_coord_le_norm (TG.x q.1 0) q.2).trans (hx q.1)
      · exact hTcov _ fun q => by simpa using (abs_coord_le_norm (TG.v q.1 0) q.2).trans (hv q.1)
    let c : codes := ⟨full TG, hcod⟩
    have hec : e.symm (e c) = c := e.symm_apply_apply c
    have hcodesEq : code TG = code (pick c) := congrArg Prod.snd (hpick c).2.symm
    refine ⟨e c, ?_, ?_, ?_⟩
    · intro i j
      dsimp only
      rw [hec]
      have he : part (pick c) = part TG := congrArg Prod.fst (hpick c).2
      simpa [part] using congrFun he (i,j)
    · intro i
      dsimp only
      rw [hec]
      have hpos : posGrid b (fun l => TG.x l 0) = posGrid b (fun l => (pick c).x l 0) :=
        congrArg Prod.fst hcodesEq
      exact norm_sub_le_of_posGrid_eq hb hpos i
    · intro i
      dsimp only
      rw [hec]
      have hvel : velGrid b (fun l => TG.v l 0) = velGrid b (fun l => (pick c).v l 0) :=
        congrArg Prod.snd hcodesEq
      exact norm_sub_le_of_velGrid_eq hb hvel i



theorem lemma_poly_closed {k_star : ℕ} (E : ℝ → R3 → R3) (L₀ C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax)
    (hE_bound : ∀ t x, ‖E t x‖ ≤ Emax)
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ L₀ * ‖x - y‖) :
    ∃ C C₂ : ℝ, 0 < C ∧ 0 < C₂ ∧
      ∀ (k : ℕ), k ≤ k_star →
        ∀ (N s b : ℝ), 3 ≤ N → 0 ≤ s → s ≤ 1 →
          N⁻¹ ≤ b → b ≤ N ^ (-(1 / 3 : ℝ)) →
            ∃ (M : ℕ) (reps : Fin M → TestGroup k),
              (M : ℝ) ≤ (N : ℝ) ^ C₂ ∧
              (∀ r, IsNetGroup E L₀ C₀ Emax b N s (reps r).cls (reps r)) ∧
              ∀ (cls : Fin k → ℕ) (TG : TestGroup k),
                IsNetGroup E L₀ C₀ Emax b N s cls TG →
                ∃ r : Fin M,
                  (∀ i j, (reps r).cls i = (reps r).cls j ↔ TG.cls i = TG.cls j) ∧
                  (∀ i, ∀ t ∈ Icc 0 s, ‖TG.x i t - (reps r).x i t‖ + ‖TG.v i t - (reps r).v i t‖ ≤ C * b) := by
  obtain ⟨C,D,hc,hd,net⟩ := lemma_1_5_net (k_star := k_star) E L₀ C₀ Emax hL₀ hC₀ hEmax hE_bound hE_lip
  let A := (2:ℝ)^(k_star*k_star)*(2*C₀+3)^(6*k_star)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨max 6 (2*C),max D (A + ↑(6*k_star)),by positivity,lt_max_of_lt_left hd,?_⟩
  intro k hk N s b hN hs hs1 hb hb'
  have hn : 1 ≤ N := by linarith
  have hn' : 0 < N := by linarith
  have bp := (inv_pos.mpr hn').trans_le hb
  rcases hs.eq_or_lt with h|h
  · subst s
    obtain ⟨m,r,hm,hr,cov⟩ := zero_all (k := k) E L₀ C₀ Emax hC₀ hn hb
    refine ⟨m,r,hm.trans ?_,hr,?_⟩
    · rw [mul_pow,← mul_assoc]
      have hlog : 1 ≤ Real.log N :=
        ((Real.lt_log_iff_exp_lt hn').mpr (Real.exp_one_lt_three.trans_le hN)).le
      have bound : A ≤ N ^ A := by
        rw [Real.rpow_def_of_pos hn']
        exact (show A ≤ Real.log N * A + 1 by nlinarith).trans (Real.add_one_le_exp _)
      apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hn (le_max_right ..))
      rw [Real.rpow_add hn',Real.rpow_natCast]
      exact mul_le_mul ((mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (Nat.mul_le_mul hk hk)) (pow_le_pow_right₀ (by linarith : 1 ≤ 2*C₀+3)
        (Nat.mul_le_mul_left 6 hk)) (by positivity) (by positivity)).trans bound)
        (pow_le_pow_right₀ hn (Nat.mul_le_mul_left 6 hk)) (by positivity) (by positivity)
    · intro cls TG hTG
      obtain ⟨i,hi,hx,hv⟩ := cov TG (by rwa [hTG.cls_eq])
      refine ⟨i,hi,?_⟩
      intro j t ht
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      exact (add_le_add (hx j) (hv j)).trans ((by ring : 3*b+3*b = 6*b).le.trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) bp.le))
  obtain ⟨m,r,hm,hr,cov⟩ := net k hk N s b hN h hs1 hb hb'
  refine ⟨m,r,hm.trans (Real.rpow_le_rpow_of_exponent_le hn (le_max_left ..)),hr,?_⟩
  intro cls TG hTG
  obtain ⟨i,hi,hx,hv⟩ := cov cls TG hTG
  refine ⟨i,hi,fun j t ht => (add_le_add (hx j t ht) (hv j t ht)).trans ?_⟩
  rw [← two_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) bp.le

def NetOn {k : ℕ} (E : ℝ → R3 → R3) (L A M b N s : ℝ)
    (cls : Fin k → ℕ) (P : TestGroup k) : Prop :=
  P.N = N ∧ P.t₁ = s ∧ P.L₀ = L ∧ P.C₀ = A ∧ P.Emax = M ∧
    P.G = 1 ∧ P.cls = cls ∧ (∀ i, ∀ t ∈ P.J, P.F i t = E t (P.x i t)) ∧
    (∀ i, ∀ t ∈ P.J, ‖P.g i t‖ ≤ b)

noncomputable def replaceField {k : ℕ} (P : TestGroup k) (E : ℝ → R3 → R3)
    (h : ∀ i, ∀ t ∈ P.J, P.F i t = E t (P.x i t)) : TestGroup k :=
  { P with
    F := fun i t => E t (P.x i t)
    hF_int := fun i => (P.hF_int i).congr_ae (by
      apply (ae_restrict_iff' measurableSet_uIoc).mpr
      refine Eventually.of_forall fun t ht => ?_
      exact h i t (by simpa [GroupSystem.J,uIcc_of_le P.ht] using uIoc_subset_uIcc ht))
    hF_lip := fun i j t ht => by rw [← h i t ht,← h j t ht]; exact P.hF_lip i j t ht
    hu_int := fun i a ha b hb => (P.hu_int i a ha b hb).trans
      (intervalIntegral.integral_congr (fun t ht => by rw [h i t (uIcc_subset_Icc ha hb ht)]))
    hF_bound := fun i t ht => by rw [← h i t ht]; exact P.hF_bound i t ht }

theorem lemma_poly_interval {k_star : ℕ} (E : ℝ → R3 → R3) (L₀ C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax)
    {T : ℝ} (hT : T ≤ 1)
    (hE_bound : ∀ t ∈ Icc 0 T, ∀ x, ‖E t x‖ ≤ Emax)
    (hE_lip : ∀ t ∈ Icc 0 T, ∀ x y, ‖E t x - E t y‖ ≤ L₀ * ‖x - y‖) :
    ∃ C C₂ : ℝ, 0 < C ∧ 0 < C₂ ∧
      ∀ (k : ℕ), k ≤ k_star →
        ∀ (N s b : ℝ), 3 ≤ N → 0 ≤ s → s ≤ T →
          N⁻¹ ≤ b → b ≤ N ^ (-(1 / 3 : ℝ)) →
            ∃ (M : ℕ) (reps : Fin M → TestGroup k),
              (M : ℝ) ≤ (N : ℝ) ^ C₂ ∧
              (∀ r, NetOn E L₀ C₀ Emax b N s (reps r).cls (reps r)) ∧
              ∀ (cls : Fin k → ℕ) (TG : TestGroup k),
                NetOn E L₀ C₀ Emax b N s cls TG →
                ∃ r : Fin M,
                  (∀ i j, (reps r).cls i = (reps r).cls j ↔ TG.cls i = TG.cls j) ∧
                  (∀ i, ∀ t ∈ Icc 0 s, ‖TG.x i t - (reps r).x i t‖ + ‖TG.v i t - (reps r).v i t‖ ≤ C * b) := by
  let F := fun t x => if t ∈ Icc 0 T then E t x else (0:R3)
  have bd (t x) : ‖F t x‖ ≤ Emax := by
    unfold F
    split
    · exact hE_bound t ‹_› x
    simpa using hEmax
  have lip (t x y) : ‖F t x - F t y‖ ≤ L₀*‖x-y‖ := by
    unfold F
    split
    · exact hE_lip t ‹_› x y
    simpa using mul_nonneg hL₀ (norm_nonneg (x-y))
  obtain ⟨C,D,hc,hd,H⟩ := lemma_poly_closed (k_star := k_star) F L₀ C₀ Emax hL₀ hC₀ hEmax bd lip
  refine ⟨C,D,hc,hd,?_⟩
  intro k hk N s b hn hs hst hb hb'
  obtain ⟨m,r,hm,hr,cov⟩ := H k hk N s b hn hs (hst.trans hT) hb hb'
  have sub (P : TestGroup k) (e : P.t₁ = s) : P.J ⊆ Icc 0 T := by
    rw [GroupSystem.J,P.ht₀,e]
    exact Icc_subset_Icc_right hst
  refine ⟨m,r,hm,?_,?_⟩
  · intro i
    obtain ⟨a,d,e,f,g,j,l,q,w⟩ := hr i
    exact ⟨a,d,e,f,g,j,l,fun u t ht => (q u t).trans (ite_eq_left (sub _ d ht)),w⟩
  intro cls P hP
  obtain ⟨a,d,e,f,g,j,l,q,w⟩ := hP
  let Q := replaceField P F (fun i t ht => (q i t ht).trans (ite_eq_left (sub _ d ht)).symm)
  exact cov cls Q ⟨a,d,e,f,g,j,l,fun _ _ => rfl,w⟩
end CoulombR3.Section1




