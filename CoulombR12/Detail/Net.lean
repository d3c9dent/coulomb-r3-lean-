import CoulombR12.Detail.ZeroGrid

/-! R12 (l:poly) for every prefix length, including zero, and the entire precision range. This extends Section1.NetClosed to the two distinct tolerances. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.Detail
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

theorem fine_grid {k_star : ℕ} (E : ℝ → R3 → R3) (L₀ C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax)
    (hE_bound : ∀ t x, ‖E t x‖ ≤ Emax)
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ L₀ * ‖x - y‖) :
    ∃ C Cexp : ℝ, 0 < C ∧ 0 < Cexp ∧
      ∀ (k : ℕ), k ≤ k_star →
        ∀ (N s b : ℝ), 3 ≤ N → 0 ≤ s → s ≤ 1 →
          N⁻¹ ≤ b → b ≤ N ^ (-(1 / 3 : ℝ)) →
          ∀ δ : ℝ, N⁻¹ ≤ δ → δ ≤ 1 →
            ∃ (M : ℕ) (reps : Fin M → TestGroup k),
              (M : ℝ) ≤ Real.exp (Cexp * (Real.log N + δ⁻¹)) ∧
              (∀ r, IsNetGroup E L₀ C₀ Emax b N s (reps r).cls (reps r)) ∧
              ∀ (cls : Fin k → ℕ) (TG : TestGroup k),
                IsNetGroup E L₀ C₀ Emax b N s cls TG →
                ∃ r : Fin M,
                  (∀ i j, (reps r).cls i = (reps r).cls j ↔ TG.cls i = TG.cls j) ∧
                  (∀ i, ∀ t ∈ Icc 0 s, ‖TG.x i t - (reps r).x i t‖ ≤ C * δ * b) ∧
                  (∀ i, ∀ t ∈ Icc 0 s, ‖TG.v i t - (reps r).v i t‖ ≤ C * b) := by
  obtain ⟨C,D,hc,hd,net⟩ := net_cover_all_classes_le (k_star:=k_star) E L₀ C₀ Emax hL₀ hC₀ hEmax
    hE_bound hE_lip
  let A := (2:ℝ)^(k_star*k_star)*(2*C₀+3)^(6*k_star)
  let U := A + ↑(12*k_star)
  refine ⟨max 3 C,max U D,lt_max_of_lt_right hc,lt_max_of_lt_right hd,?_⟩
  intro k hk N s b hN hs hs1 hb hb' δ hδ hδ'
  have hn : 1 ≤ N := by linarith
  have hp : 0 < N := by linarith
  have bp := (inv_pos.mpr hp).trans_le hb
  have dp := (inv_pos.mpr hp).trans_le hδ
  have hlog : 1 ≤ Real.log N :=
    ((Real.lt_log_iff_exp_lt hp).mpr (Real.exp_one_lt_three.trans_le hN)).le
  have hw : 0 ≤ Real.log N + δ⁻¹ := by positivity
  rcases hs.eq_or_lt with h|h
  · subst s
    have mesh : (N^2)⁻¹ ≤ δ * b := by
      rw [sq,mul_inv]
      exact mul_le_mul hδ hb (by positivity) dp.le
    obtain ⟨m,r,hm,hr,cov⟩ := zero_grid (k:=k) E L₀ C₀ Emax hC₀ (N:=N) (b:=b)
      (one_le_pow₀ hn) mesh
    refine ⟨m,r,hm.trans ?_,hr,?_⟩
    · rw [mul_pow,← mul_assoc,← pow_mul,show 2*(6*k)=12*k by omega]
      have bound : A ≤ N ^ A := by
        rw [Real.rpow_def_of_pos hp]
        have ap : 0 ≤ A := by unfold A; positivity
        exact (show A ≤ Real.log N * A + 1 by nlinarith).trans (Real.add_one_le_exp _)
      apply le_trans (b:=N^U)
      · rw [show U=A+↑(12*k_star) from rfl,Real.rpow_add hp,Real.rpow_natCast]
        exact mul_le_mul ((mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
          (Nat.mul_le_mul hk hk)) (pow_le_pow_right₀ (by linarith : 1 ≤ 2*C₀+3)
          (Nat.mul_le_mul_left 6 hk)) (by positivity) (by positivity)).trans bound)
          (pow_le_pow_right₀ hn (Nat.mul_le_mul_left 12 hk)) (by positivity) (by positivity)
      · rw [Real.rpow_def_of_pos hp,mul_comm (Real.log N)]
        have hu : 0 ≤ U := by unfold U A; positivity
        exact Real.exp_le_exp.mpr (mul_le_mul (le_max_left ..) (le_add_of_nonneg_right
          (by positivity)) (by linarith) (hu.trans (le_max_left ..)))
    · intro cls TG hTG
      obtain ⟨i,hi,hx,hv⟩ := cov TG (by rwa [hTG.cls_eq])
      refine ⟨i,hi,?_,?_⟩
      · intro j t ht
        obtain rfl : t = 0 := le_antisymm ht.2 ht.1
        rw [mul_assoc]
        exact (hx j).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
      · intro j t ht
        obtain rfl : t = 0 := le_antisymm ht.2 ht.1
        exact (hv j).trans (mul_le_mul (le_max_left ..) (mul_le_of_le_one_left bp.le hδ')
          (by positivity) (by positivity))
  obtain ⟨m,r,hm,hr,cov⟩ := net k hk N s b hN h hs1 hb hb' δ hδ hδ'
  refine ⟨m,r,hm.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_right ..) hw)),hr,?_⟩
  intro cls TG hTG
  obtain ⟨i,hi,hx,hv⟩ := cov cls TG hTG
  exact ⟨i,hi,fun j t ht => (hx j t ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) dp.le) bp.le),
    fun j t ht => (hv j t ht).trans (mul_le_mul_of_nonneg_right (le_max_right ..) bp.le)⟩

/-- R12, net lemma. No field values outside the time interval are used. -/
theorem lemma_poly {k_star : ℕ} (E : ℝ → R3 → R3) (L₀ C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax)
    {T : ℝ} (hT : T ≤ 1)
    (hE_bound : ∀ t ∈ Icc 0 T, ∀ x, ‖E t x‖ ≤ Emax)
    (hE_lip : ∀ t ∈ Icc 0 T, ∀ x y, ‖E t x - E t y‖ ≤ L₀ * ‖x - y‖) :
    ∃ C Cexp : ℝ, 0 < C ∧ 0 < Cexp ∧
      ∀ (k : ℕ), k ≤ k_star →
        ∀ (N s b : ℝ), 3 ≤ N → 0 ≤ s → s ≤ T →
          N⁻¹ ≤ b → b ≤ N ^ (-(1 / 3 : ℝ)) →
          ∀ δ : ℝ, N⁻¹ ≤ δ → δ ≤ 1 →
            ∃ (M : ℕ) (reps : Fin M → TestGroup k),
              (M : ℝ) ≤ Real.exp (Cexp * (Real.log N + δ⁻¹)) ∧
              (∀ r, NetOn E L₀ C₀ Emax b N s (reps r).cls (reps r)) ∧
              ∀ (cls : Fin k → ℕ) (TG : TestGroup k),
                NetOn E L₀ C₀ Emax b N s cls TG →
                ∃ r : Fin M,
                  (∀ i j, (reps r).cls i = (reps r).cls j ↔ TG.cls i = TG.cls j) ∧
                  (∀ i, ∀ t ∈ Icc 0 s, ‖TG.x i t - (reps r).x i t‖ ≤ C * δ * b) ∧
                  (∀ i, ∀ t ∈ Icc 0 s, ‖TG.v i t - (reps r).v i t‖ ≤ C * b) := by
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
  obtain ⟨C,D,hc,hd,H⟩ := fine_grid (k_star := k_star) F L₀ C₀ Emax hL₀ hC₀ hEmax bd lip
  refine ⟨C,D,hc,hd,?_⟩
  intro k hk N s b hn hs hst hb hb' δ hδ hδ'
  obtain ⟨m,r,hm,hr,cov⟩ := H k hk N s b hn hs (hst.trans hT) hb hb' δ hδ hδ'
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

end
end CoulombR12.Detail
