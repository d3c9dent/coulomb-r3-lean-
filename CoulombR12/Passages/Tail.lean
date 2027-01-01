import CoulombR12.Passages.Mass

/-! Central and remote contributions have different scales. No uniform
lower bound on the radius away from the main minimum is assumed. -/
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

namespace LocalLaw

variable (H : LocalLaw N Q f s T ℓ c)
include H

theorem outside (me : MeasurableSet E) (sub : E ⊆ Icc 0 s) :
    (∫ t in E \ {t | |t-first f s| ≤ ℓ}, (N*f t^3)⁻¹) ≤ cost T ℓ c 3 * second N Q f s ℓ :=
  (H.cellmass (H.nonneg ℓ)
    (me.diff (measurableSet_le (continuous_id'.sub continuous_const).abs.measurable measurable_const))
    (sdiff_subset.trans sub) (fun _ h => H.away (sub h.1) (le_of_not_ge h.2))).1

theorem moment :
    (∫ t in Icc (0:ℝ) s, |t-first f s|/(N*f t^3)) ≤
      (c^3)⁻¹*pulseTheta N (f (first f s)) Q + T * cost T ℓ c 3 * second N Q f s ℓ := by
  let I := {t : ℝ | |t-first f s| ≤ ℓ}
  have m : MeasurableSet I :=
    measurableSet_le (continuous_id'.sub continuous_const).abs.measurable measurable_const
  have hv := H.moment_int (first f s)
  have e : Icc (0:ℝ) s \ I ⊆ Icc 0 s := sdiff_subset
  rw [← integral_inter_add_sdiff m hv]
  refine add_le_add (H.compare H.first_mem (H.pos _ H.first_mem) H.cp
    (measurableSet_Icc.inter m) inter_subset_left (fun t z =>
      H.low _ H.first_mem t z.1 z.2 (H.minimum z.1))).2.1 ?_
  rw [mul_assoc T]
  refine le_trans (b := ∫ t in Icc 0 s \ I, T * (N*f t^3)⁻¹) ?_ ?_
  · refine setIntegral_mono_on (hv.mono_set e) (((H.integrable 3).mono_set e).const_mul T)
      (measurableSet_Icc.diff m) (fun t z => ?_)
    have a := e z
    have b := H.first_mem
    have l : |t-first f s| ≤ T := abs_le.mpr
      ⟨by linarith [a.1,b.2,H.st],by linarith [a.2,b.1,H.st]⟩
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right l (by positivity [H.count,H.pos t a])
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (H.outside measurableSet_Icc Subset.rfl) (H.time.trans H.st)

theorem cubic_tail (mn : 0 ≤ M) :
    (∫ t in Icc (0 : ℝ) s ∩ {t | M * (f (first f s)/Q) ≤ |t-first f s|}, (N*f t^3)⁻¹) ≤
      (c ^ 3)⁻¹ * peak N Q f s * ((1 + M) ^ 2)⁻¹ + cost T ℓ c 3 * second N Q f s ℓ := by
  let I := {t : ℝ | |t-first f s| ≤ ℓ}
  let J := {t : ℝ | M * (f (first f s)/Q) ≤ |t-first f s|}
  have m : MeasurableSet I :=
    measurableSet_le (continuous_id'.sub continuous_const).abs.measurable measurable_const
  have j : MeasurableSet J :=
    measurableSet_le measurable_const (continuous_id'.sub continuous_const).abs.measurable
  have fp := H.pos _ H.first_mem
  have qp := H.speed
  have e : Icc 0 s ∩ J ⊆ Icc 0 s := inter_subset_left
  rw [← integral_inter_add_sdiff m ((H.integrable 3).mono_set e)]
  refine add_le_add ?_ (H.outside (measurableSet_Icc.inter j) e)
  rw [inter_right_comm]
  refine ((H.compare H.first_mem fp H.cp (measurableSet_Icc.inter m) inter_subset_left
    (fun t z => H.low _ H.first_mem t z.1 z.2 (H.minimum z.1))).2.2
      _ (mul_nonneg mn (div_pos fp qp).le)).trans_eq ?_
  rw [show f (first f s) + Q*(M*(f (first f s)/Q)) = f (first f s)*(1+M) by field_simp]
  simp only [peak,height,mul_pow,mul_inv]
  ring

theorem total :
    (∫ t in Icc (0:ℝ) s, (N*f t^3)⁻¹) ≤ cost T ℓ c 3 * peak N Q f s ∧
    (∫ t in Icc (0:ℝ) s, (N*f t^2)⁻¹) ≤
      2 * cost T ℓ c 2 * pulseTheta N (f (first f s)) Q * Q :=
  H.cutoff (H.pos _ H.first_mem) measurableSet_Icc Subset.rfl (fun _ ht => H.minimum ht)

end LocalLaw

end Passages
end
end CoulombR12
