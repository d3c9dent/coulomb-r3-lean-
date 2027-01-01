import CoulombR12.KernelDetails.Profile

/-! Uniform integrability of the smoothed time weight. The diagonal is discarded only for Lebesgue time measure. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.KernelDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open ProbabilityTheory
variable {p q p' q' t t' C M R D d a b s c v r l lam A : ℝ}
  {X V Z U : ℝ → R3} {J : Set ℝ}
set_option synthInstance.maxSize 8192

def weight (J : Set ℝ) (t lam q : ℝ) :=
  ∫⁻ s in J, ENNReal.ofReal (smooth lam q |t-s|)

theorem weight_le (lp : 0 < lam) (qp : 0 < q) (J : Set ℝ) (t : ℝ) :
    weight J t lam q ≤ 6 := by
  have h : ∀ᵐ s : ℝ, ENNReal.ofReal (smooth lam q |t-s|) ≤
      ENNReal.ofReal lam * ENNReal.ofReal (piece lam q |t-s|) := by
    have i : ∀ᵐ s : ℝ, s ≠ t := ae_iff.mpr (by simp)
    filter_upwards [i] with s e
    rw [←ENNReal.ofReal_mul lp.le]
    exact ENNReal.ofReal_le_ofReal (profile lp qp (abs_pos.mpr (sub_ne_zero.mpr e.symm))).1
  unfold weight
  refine (setLIntegral_le_lintegral J _).trans ((lintegral_mono_ae h).trans ?_)
  rw [lintegral_const_mul _ (by unfold piece; fun_prop)]
  refine (mul_le_mul (le_refl _) (lintegral_min_WB2_le lp qp t) zero_le zero_le).trans_eq ?_
  rw [←ENNReal.ofReal_mul lp.le,mul_div_cancel₀ _ lp.ne']
  norm_num

lemma control {Φ : ℝ → ℝ≥0∞} (lp : 0 < lam) (qp : 0 < q) (bp : 0 < b) (mn : 0 ≤ M)
    (m : MeasurableSet J)
    (h : ∀ s ∈ J, s ≠ t →
      Φ s ≤ ENNReal.ofReal M * ENNReal.ofReal (piece lam q |t-s|)) :
    ENNReal.ofReal (lam/b) * (∫⁻ s in J, Φ s) ≤
      ENNReal.ofReal (3*M/b) * weight J t lam q := by
  have i : ∀ᵐ s ∂volume.restrict J, s ≠ t := ae_restrict_of_ae (ae_iff.mpr (by simp))
  have e : ∀ᵐ s ∂volume.restrict J,
      Φ s ≤ ENNReal.ofReal (3*M/lam) * ENNReal.ofReal (smooth lam q |t-s|) := by
    filter_upwards [i,ae_restrict_mem m] with s ne a
    refine (h _ a ne).trans ?_
    rw [←ENNReal.ofReal_mul mn,←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div,le_div_iff₀ lp]
    linarith only [mul_le_mul_of_nonneg_left
      (profile lp qp (abs_pos.mpr (sub_ne_zero.mpr ne.symm))).2 mn]
  refine (mul_le_mul (le_refl _) (lintegral_mono_ae e) zero_le zero_le).trans_eq ?_
  rw [lintegral_const_mul _ (by unfold smooth; fun_prop),←mul_assoc,←ENNReal.ofReal_mul (by positivity),
    show lam/b*(3*M/lam) = 3*M/b by field_simp]
  rfl

end
end CoulombR12.KernelDetails
