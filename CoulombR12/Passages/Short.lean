import CoulombR12.Passages.Energy

/-! Lemma pass:short. The first moment of the field is required only
on the two endpoint dates of the virial argument. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages
variable {T L N Q C D A M R G p q a b s t u η ε τ ℓ r d : ℝ} {P : IsolatedPair}
    {m n k : ℕ} {E I : Set ℝ}
 {B : Bounds}

namespace Condition

theorem elapsed (h : Condition B P) (ha : a ∈ Icc 0 P.s) (hb : b ∈ Icc 0 P.s)
    (hab : a ≤ b) (gap : |b-a| ≤ Local.localTime B.D) :
    P.Q * (b-a) ≤ B.passage * (P.r a + P.r b) := by
  have budget : (∫ t in a..b, (t-a) * B.D) ≤ 1/16 := by
    refine (intervalIntegral.integral_mono_on hab
      ((continuous_id'.sub continuous_const).mul continuous_const |>.intervalIntegrable a b)
      (intervalIntegrable_const (c := (b-a)*B.D))
      (fun t ht => mul_le_mul_of_nonneg_right (sub_le_sub ht.2 (le_refl a)) B.dn)).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have u := Local.localTime_le B.dn gap
    rw [sq_abs] at u
    linarith only [u]
  have mass : (∫ _ in a..b, B.D) ≤ B.D := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact mul_le_of_le_one_left B.dn (by linarith [ha.1,hb.2,h.one])
  exact P.radial_duration_bound h.one hab ha hb B.ep B.mp.le B.dn h.energy.1
    (fun t ht => (h.size ht).1) (fun t ht => (h.size ht).2) h.small.virial
    (D := fun _ => B.D) intervalIntegrable_const (fun _ _ => B.dn) budget mass
    (fun t ht => by rw [← h.field]; exact P.hE_le t (Icc_subset_Icc ha.1 hb.2 ht))

theorem speed (h : Condition B P) (ht : t ∈ Icc 0 P.s) : ‖P.v t‖ ≤ B.hi * P.Q := by
  rw [P.hv_eq t ht]
  refine (norm_add_le ..).trans ((add_le_add (h.size ht).1 (P.hg_le t ht)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl h.eps) P.hQ.le

theorem upper (h : Condition B P) (hτ : τ ∈ Icc 0 P.s) (ht : t ∈ Icc 0 P.s) :
    P.r t ≤ B.hi * (P.r τ + P.Q * |t-τ|) := by
  have hdisp : ‖P.y t - P.y τ‖ ≤ B.hi * P.Q * |t - τ| := by
    rw [P.hy_int τ hτ t ht]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun _ hu => h.speed (uIcc_subset_Icc hτ ht (uIoc_subset_uIcc hu)))
  have h₁ : P.r t ≤ P.r τ + ‖P.y t - P.y τ‖ := by
    simpa only [IsolatedPair.r, add_sub_cancel] using norm_add_le (P.y τ) (P.y t - P.y τ)
  rw [mul_add, ← mul_assoc]
  exact h₁.trans (add_le_add (le_mul_of_one_le_left (P.r_pos hτ).le B.high) hdisp)

theorem radial (h : Condition B P) (hτ : τ ∈ Icc 0 P.s) (ht : t ∈ Icc 0 P.s)
    (gap : |t-τ| ≤ Local.localTime B.D) (small : P.r τ ≤ P.r t) :
    B.c * (P.r τ + P.Q * |t-τ|) ≤ P.r t := by
  have e : P.Q * |t-τ| ≤ B.passage * (P.r τ + P.r t) := by
    rcases le_total τ t with l|l
    · rw [abs_of_nonneg (sub_nonneg.mpr l)]
      exact h.elapsed hτ ht l gap
    · rw [abs_of_nonpos (sub_nonpos.mpr l), neg_sub, add_comm]
      exact h.elapsed ht hτ l ((abs_sub_comm τ t).trans_le gap)
  rw [Bounds.c, inv_mul_eq_div, div_le_iff₀ (by positivity [B.pp])]
  linarith only [e,small,mul_le_mul_of_nonneg_left small B.pp.le]

theorem pass_short (h : Condition B P) (tp : 0 < T) :
    (0 < cell T B.D ∧ 4*cell T B.D < T) ∧
    (∀ t ∈ Icc 0 P.s, P.Q / B.speedFactor ≤ P.phaseScale t ∧
      P.phaseScale t ≤ B.speedFactor * P.Q) ∧
    ∀ a ∈ Icc 0 P.s, ∀ b ∈ Icc 0 P.s, a ≤ b → b-a ≤ 4*cell T B.D →
      P.Q * (b-a) ≤ B.passage * (P.r a + P.r b) := by
  obtain ⟨e,f,g⟩ := cell_spec tp B.dn
  exact ⟨⟨e,f⟩,h.phase,fun a ha b hb hab l =>
    h.elapsed ha hb hab (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; exact l.trans g)⟩

end Condition
end Passages
end
end CoulombR12
