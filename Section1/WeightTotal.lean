import CoulombR3.Section1.Bulk
import CoulombR3.Section1.Weights
open MeasureTheory Set
open scoped ENNReal Interval
namespace CoulombR3.Section1

theorem variation_u {k : ℕ} (P : TestGroup k) (i : Fin k) :
    BoundedVariationOn (P.u i) (Icc 0 P.t₁) ∧
    bulkTotalVariation (P.u i) P.t₁ ≤ ∫ t in P.t₀..P.t₁, ‖P.uDeriv i t‖ := by
  let s := P.t₁
  let Fnorm := fun t => ‖P.uDeriv i t‖
  have hs0 : 0 ≤ s := P.ht₀ ▸ P.ht
  have hFnorm_nn (t) : 0 ≤ Fnorm t := norm_nonneg _
  have hFnorm_int : IntervalIntegrable Fnorm volume 0 s := by
    simpa only [P.ht₀] using (P.uDeriv_intervalIntegrable i).norm
  have heVar_le : eVariationOn (P.u i) (Icc (0 : ℝ) s) ≤
      ENNReal.ofReal (∫ t in (0:ℝ)..s, Fnorm t) := by
    unfold eVariationOn
    refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ => ?_
    have hstep : ∀ k : ℕ, k < n →
        edist (P.u i (u (k + 1))) (P.u i (u k)) ≤
          ENNReal.ofReal (∫ t in u k..u (k + 1), Fnorm t) := by
      intro k _
      rw [edist_dist, dist_eq_norm]
      apply ENNReal.ofReal_le_ofReal
      have mem (j) : u j ∈ P.J := by rw [GroupSystem.J,P.ht₀]; exact hu_mem j
      rw [P.hu_int i _ (mem k) _ (mem (k+1))]
      exact intervalIntegral.norm_integral_le_integral_norm (hu_mono (Nat.le_succ k))
    have hsum_le : ∑ k ∈ Finset.range n, edist (P.u i (u (k + 1))) (P.u i (u k)) ≤
        ENNReal.ofReal (∑ k ∈ Finset.range n, ∫ t in u k..u (k + 1), Fnorm t) := by
      calc ∑ k ∈ Finset.range n, edist (P.u i (u (k + 1))) (P.u i (u k))
          ≤ ∑ k ∈ Finset.range n, ENNReal.ofReal (∫ t in u k..u (k + 1), Fnorm t) :=
            Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
        _ = ENNReal.ofReal (∑ k ∈ Finset.range n, ∫ t in u k..u (k + 1), Fnorm t) :=
            (ENNReal.ofReal_sum_of_nonneg fun k _ =>
              intervalIntegral.integral_nonneg (hu_mono (Nat.le_succ k)) fun t _ => hFnorm_nn t).symm
    refine hsum_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have htelesc : ∑ k ∈ Finset.range n, ∫ t in u k..u (k + 1), Fnorm t =
        ∫ t in u 0..u n, Fnorm t :=
      intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
        hFnorm_int.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le hs0]; exact hu_mem k)
          (by rw [uIcc_of_le hs0]; exact hu_mem (k + 1)))
    rw [htelesc]
    have h0_u0 : IntervalIntegrable Fnorm volume 0 (u 0) :=
      hFnorm_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hs0]; exact ⟨le_rfl, hs0⟩)
        (by rw [uIcc_of_le hs0]; exact hu_mem 0))
    have hu0_un : IntervalIntegrable Fnorm volume (u 0) (u n) :=
      hFnorm_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hs0]; exact hu_mem 0)
        (by rw [uIcc_of_le hs0]; exact hu_mem n))
    have hun_s : IntervalIntegrable Fnorm volume (u n) s :=
      hFnorm_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hs0]; exact hu_mem n)
        (by rw [uIcc_of_le hs0]; exact ⟨hs0, le_rfl⟩))
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals h0_u0 hu0_un
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals (h0_u0.trans hu0_un) hun_s
    have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..u 0, Fnorm t :=
      intervalIntegral.integral_nonneg (hu_mem 0).1 fun t _ => hFnorm_nn t
    have hnn2 : 0 ≤ ∫ t in u n..s, Fnorm t :=
      intervalIntegral.integral_nonneg (hu_mem n).2 fun t _ => hFnorm_nn t
    linarith
  refine ⟨ne_of_lt (lt_of_le_of_lt heVar_le ENNReal.ofReal_lt_top), ?_⟩
  rw [P.ht₀]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heVar_le).trans_eq
    (ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hs0 fun t _ => hFnorm_nn t))

theorem lemma_weight_total (k₀ : ℕ) (L G A E : ℝ)
    (hl : 0 ≤ L) (hg : 0 ≤ G) (ha : 0 < A) (he : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ≤ k₀, ∀ P : TestGroup k,
      P.L₀ = L → P.G = G → P.C₀ = A → P.Emax = E →
      ∀ i : Fin k, BoundedVariationOn (P.u i) (Icc 0 P.t₁) ∧
        bulkSupOn (fun t => ‖P.x i t‖ + ‖P.v i t‖) P.t₁ + bulkTotalVariation (P.u i) P.t₁ +
        (∑ e ∈ (Finset.univ : Finset (Fin k × Fin k)).filter
          (fun e => e.1 < e.2 ∧ P.sim e.1 e.2),
          (bulkSupOn (fun t => (P.N * P.r e.1 e.2 t)⁻¹) P.t₁ + P.I_int e.1 e.2 P.J)) ≤ C := by
  obtain ⟨c,hc,H⟩ := TestGroup.lemma_1_2 k₀ L G A E hl hg ha he
  refine ⟨(c+c) + ((k₀:ℝ)*k₀)*(c+c),by positivity,?_⟩
  intro k hk P h1 h2 h3 h4 i
  obtain ⟨a,b,d,e,_⟩ := H k hk P h1 h2 h3 h4
  have sub : Icc 0 P.t₁ ⊆ P.J := by rw [GroupSystem.J,P.ht₀]
  have h0 : (0:ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl,by simpa [P.ht₀] using P.ht⟩
  have bound (f : ℝ → ℝ) (h : ∀ t ∈ P.J, f t ≤ c) : bulkSupOn f P.t₁ ≤ c :=
    csSup_le ⟨_,0,h0,rfl⟩ (by rintro _ ⟨t,ht,rfl⟩; exact h t (sub ht))
  obtain ⟨bv,tv⟩ := variation_u P i
  refine ⟨bv,add_le_add (add_le_add (bound _ (a i)) (tv.trans (b i))) ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ (c+c) ?_).trans ?_
  · intro p hp
    have hs := (Finset.mem_filter.mp hp).2.2
    exact add_le_add (bound _ (d _ _ hs)) (e _ _ hs)
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  norm_cast
  exact (Finset.card_le_univ _).trans (by simp; exact Nat.mul_le_mul hk hk)
end CoulombR3.Section1

