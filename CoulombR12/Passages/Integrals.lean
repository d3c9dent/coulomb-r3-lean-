import CoulombR12.Passages.Peaks
import CoulombR3.Section2.PulseProfileTime

/-! Integrate a comparison profile on the whole prefix, then use the
comparison only on the specified set. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages
variable {T L N Q C D A M R G p q a b s t u η ε τ ℓ r d : ℝ} {P : IsolatedPair}
    {m n k : ℕ} {E I : Set ℝ}

variable {f : ℝ → ℝ} {c : ℝ}

namespace Trace
variable (H : Trace N Q f s)
include H

theorem density (k : ℕ) : ContinuousOn (fun t => (N * f t ^ k)⁻¹) (Icc 0 s) :=
  (continuousOn_const.mul (H.cont.pow k)).inv₀
    fun t ht => (mul_pos H.count (pow_pos (H.pos t ht) _)).ne'

theorem integrable (k : ℕ) : IntegrableOn (fun t => (N * f t ^ k)⁻¹) (Icc 0 s) :=
  (H.density k).integrableOn_compact isCompact_Icc

theorem moment_int (τ : ℝ) :
    IntegrableOn (fun t => |t-τ|/(N*f t^3)) (Icc 0 s) := by
  simp_rw [div_eq_mul_inv]
  exact (((continuous_id'.sub continuous_const).abs.continuousOn).mul
    (H.density 3)).integrableOn_compact isCompact_Icc

theorem compare (ht : τ ∈ Icc 0 s) (pp : 0 < p) (cp : 0 < c)
    (me : MeasurableSet E) (sub : E ⊆ Icc 0 s)
    (low : ∀ t ∈ E, c*(p+Q*|t-τ|) ≤ f t) :
    ((∫ t in E, (N*f t^2)⁻¹) ≤ (2/c^2)*pulseTheta N p Q*Q) ∧
    ((∫ t in E, |t-τ|/(N*f t^3)) ≤ (c^3)⁻¹*pulseTheta N p Q) ∧
    ∀ d : ℝ, 0 ≤ d → (∫ t in E ∩ {t | d ≤ |t-τ|}, (N*f t^3)⁻¹) ≤
      (N*c^3)⁻¹ * (Q * (p + Q*d)^2)⁻¹ := by
  let g (t : ℝ) := c * (p+Q*|t-τ|)
  have np := H.count
  have qp := H.speed
  have J : Trace N Q g s := ⟨np, qp, H.time, by unfold g; fun_prop,
    fun t _ => by unfold g; positivity⟩
  have a := IsolatedPair.lemma_2_3_pulse_integrals np pp qp cp H.time ht J.cont
    (fun _ _ => le_rfl)
  rw [intervalIntegral.integral_of_le H.time, intervalIntegral.integral_of_le H.time,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,one_div] at a
  have d (k : ℕ) (t : ℝ) (u : t ∈ E) : (N*f t^k)⁻¹ ≤ (N*g t^k)⁻¹ :=
    inv_anti₀ (mul_pos np (pow_pos (J.pos t (sub u)) _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (J.pos t (sub u)).le (low t u) _) np.le)
  have nn (k : ℕ) (t : ℝ) (u : t ∈ Icc 0 s) : 0 ≤ (N*g t^k)⁻¹ := by positivity [J.pos t u]
  refine ⟨?_,?_,?_⟩
  · exact (setIntegral_mono_on ((H.integrable 2).mono_set sub) ((J.integrable 2).mono_set sub)
      me (d 2)).trans ((setIntegral_mono_set (J.integrable 2)
        ((ae_restrict_mem measurableSet_Icc).mono (nn 2)) sub.eventuallySubset).trans a.1)
  · refine (setIntegral_mono_on ((H.moment_int τ).mono_set sub)
      ((J.moment_int τ).mono_set sub) me (fun t u => ?_)).trans
        ((setIntegral_mono_set (J.moment_int τ) ?_ sub.eventuallySubset).trans a.2)
    · rw [div_eq_mul_inv,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (d 3 t u) (abs_nonneg _)
    · exact (ae_restrict_mem measurableSet_Icc).mono (fun t u => by
        change 0 ≤ |t-τ|/(N*g t^3); rw [div_eq_mul_inv]; exact mul_nonneg (abs_nonneg _) (nn 3 t u))
  · intro D dn
    have m : MeasurableSet {t : ℝ | D ≤ |t-τ|} :=
      measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable
    have l := pulse_time_tail_of_dominated pp qp ht dn (K := (N*c^3)⁻¹) (by positivity)
      (J.integrable 3) (fun t _ => by simp only [g,mul_pow,mul_inv,mul_assoc,le_refl])
    have b : E ∩ {t : ℝ | D ≤ |t-τ|} ⊆ Icc 0 s ∩ {t | D ≤ |t-τ|} :=
      fun t u => ⟨sub u.1,u.2⟩
    have u := b.trans inter_subset_left
    exact (setIntegral_mono_on ((H.integrable 3).mono_set u) ((J.integrable 3).mono_set u)
      (me.inter m) (fun t j => d 3 t j.1)).trans
      ((setIntegral_mono_set ((J.integrable 3).mono_set inter_subset_left)
        ((ae_restrict_mem (measurableSet_Icc.inter m)).mono (fun t j => nn 3 t j.1))
        b.eventuallySubset).trans l)

theorem cubic (ht : τ ∈ Icc 0 s) (pp : 0 < p) (cp : 0 < c)
    (me : MeasurableSet E) (sub : E ⊆ Icc 0 s)
    (low : ∀ t ∈ E, c*(p+Q*|t-τ|) ≤ f t) :
    (∫ t in E, (N*f t^3)⁻¹) ≤ (c^3)⁻¹ * (N*p^2*Q)⁻¹ := by
  have j := (H.compare ht pp cp me sub low).2.2 0 le_rfl
  simp only [abs_nonneg, ofPred_true, inter_univ, mul_zero,add_zero] at j
  exact j.trans_eq (by simp only [mul_inv]; ring)
end Trace

end Passages
end
end CoulombR12
