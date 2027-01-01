import CoulombR12.ConcentrationDetails.Raw
import CoulombR12.ProbeDetails.Deterministic

/-! One envelope on all six tests, every label, every sample, and every subwindow of a prefix including s = 0. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ConcentrationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D : ℝ} {i : Fin k} {X V : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]
variable {S : CharacteristicSample B n Ω} {j : Fin n} {g : PhasePoint → ℝ}

open ProbeDetails

theorem large (ns : 256 ≤ n) : 1 ≤ probeLog n := by
  have p : (256:ℝ) ≤ n := by exact_mod_cast ns
  have u : 0 < (n:ℝ) := by linarith
  exact (Real.le_log_iff_exp_le u).mpr (by linarith [Real.exp_one_lt_d9])

theorem envelope (B : VlasovBackground) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 256 ≤ n →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B n Ω)
      {R : ℝ}, ProbeScaleOK n R → ∀ s ∈ Icc 0 B.T,
      ∀ {k} (P : GroupSystem k), Probe B n K R s P →
      ∀ i, ∀ J : Set ℝ, J ⊆ Icc 0 s → ∀ j ω r,
        |tests B (P.x i) (P.v i) R J r (S.Z j ω)| ≤ C*probeLog n/R := by
  obtain ⟨A,ap,e⟩ := probeSingleBounds_of_isProbeMember B K
  refine ⟨max 1 A,by positivity,?_⟩
  intro n ns Ω _ S R ok s st k P h i J sub j ω r
  have rp := ok.1
  have ln := large ns
  have lp := zero_lt_one.trans_le ln
  have z : probeSingleBounds (P.x i) (P.v i)
      (fun l t => S.Y l t ω) (fun l t => S.U l t ω) R s A := by
    rcases st.1.eq_or_lt with q|q
    · subst s
      exact probeSingleBounds_zero ap.le rp lp.le
    obtain ⟨Q,m,u,v⟩ := realize h (by omega) ok st.2 i
    rw [←u,←v]
    exact e ns S ω R s rp ((ProbeDetails.scale ns ok).2.1) q st.2 ok.2.2.1 Q i m
  have x := P.hx_cont i
  have v := P.hv_cont i
  rw [h.start,h.finish] at x v
  have y := (S.continuousOn_Y j ω).mono (Icc_subset_Icc_right st.2)
  have u := (S.continuousOn_U j ω).mono (Icc_subset_Icc_right st.2)
  have l : A*probeLog n/R ≤ max 1 A*probeLog n/R := by gcongr; exact le_max_right ..
  rcases r with r|r
  · fin_cases r
    · change |probeHit20Var B (P.x i) (P.v i) R J (S.Z j ω)| ≤ _
      unfold probeHit20Var
      split
      · rw [abs_of_pos (inv_pos.mpr rp),←one_div]
        exact div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le (le_max_left ..) ln) rp.le
      rw [abs_zero]
      positivity
    · change |probeAVar B (P.x i) (P.v i) R J (S.Z j ω)| ≤ _
      unfold probeAVar
      refine le_trans ?_ ((z j).1.trans l)
      exact raw_le x v y u rp 2 (fun t ht => ⟨sub ht.1,ht.2⟩)
    change |probeThirdVar B (P.x i) (P.v i) R J (S.Z j ω)| ≤ _
    unfold probeThirdVar
    rw [abs_mul,abs_of_pos rp]
    refine le_trans ?_ l
    refine (mul_le_mul_of_nonneg_left ((raw_le x v y u rp 3 ?_).trans (z j).2) rp.le).trans_eq ?_
    · exact fun t ht => ⟨sub ht.1,ht.2⟩
    field_simp
  exact (PiLp.norm_apply_le (probeFieldVar B (P.x i) (P.v i) R J (S.Z j ω)) r).trans
    ((field_le x v y u rp sub).trans ((z j).1.trans l))

end
end CoulombR12.ConcentrationDetails
