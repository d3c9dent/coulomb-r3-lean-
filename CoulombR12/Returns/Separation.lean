import CoulombR12.Returns.Motion
import CoulombR3.Section2.RoughShortFlow

/-! R12 Lemma 1.3. The only smallness requirement concerns the length
of this leg. Both time orders are covered, even across the free extension.
We assume the integral equations directly and need the acceleration bound
only almost everywhere. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Local
variable {a b H r : ℝ} {y u g : ℝ → R3} {v : R3}

theorem length_le {t : ℝ} (ht : t ∈ uIcc a b) : |t-a| ≤ |b-a| := by
  rcases le_total a b with h|h
  · rw [uIcc_of_le h] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [ht.2]
  rw [uIcc_of_ge h] at ht
  rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_of_nonpos (sub_nonpos.mpr h)]
  linarith [ht.1]

theorem algebra {M X q e : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ M)
    (h : (1+r)*q ≤ r) (a : M ≤ X + q*M) (b : e ≤ q*M) :
    e ≤ r*X := by
  have u := mul_le_mul_of_nonneg_right h hm
  have v := mul_le_mul_of_nonneg_left a hr
  linarith

theorem separation_error (hH : 0 ≤ H) (hr : 0 ≤ r) (short : (1+r)*(H*|b-a|^2) ≤ r)
    (hy : ContinuousOn y (uIcc a b)) (hu : ContinuousOn u (uIcc a b))
    (pos : ∀ t ∈ uIcc a b, y t = ∫ s in a..t, u s)
    (vel : ∀ t ∈ uIcc a b, u t - v = ∫ s in a..t, g s)
    (bound : ∀ᵐ t ∂volume.restrict (uIcc a b), ‖g t‖ ≤ H * ‖y t‖) :
    ‖y b - (b-a) • v‖ ≤ r * (|b-a| * ‖v‖) := by
  obtain ⟨m,hm,top⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hy.norm
  let M := ‖y m‖
  let L := |b-a|
  have nn := norm_nonneg (y m)
  have lp := abs_nonneg (b-a)
  have acc (t : ℝ) (ht : t ∈ uIcc a b) : ‖u t - v‖ ≤ H*M*L := by
    rw [vel t ht]
    have g₀ := ae_restrict_of_ae_restrict_of_subset (uIoc_subset_uIcc.trans
      (uIcc_subset_uIcc_left ht)) bound
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (C:=H*M) ?_) (mul_le_mul_of_nonneg_left (length_le ht) (mul_nonneg hH nn))
    filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mp g₀] with s e hs
    exact (e hs).trans (mul_le_mul_of_nonneg_left (top (uIcc_subset_uIcc_left ht
      (uIoc_subset_uIcc hs))) hH)
  have dev (t : ℝ) (ht : t ∈ uIcc a b) :
      ‖y t - (t-a) • v‖ ≤ H*L^2*M := by
    have hi := (hu.mono (uIcc_subset_uIcc_left ht)).intervalIntegrable (μ:=volume)
    rw [pos t ht,←intervalIntegral.integral_const,←intervalIntegral.integral_sub hi
      intervalIntegrable_const]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=H*M*L)
      (fun s hs => acc s (uIcc_subset_uIcc_left ht (uIoc_subset_uIcc hs)))).trans
    exact (mul_le_mul_of_nonneg_left (length_le ht)
      (mul_nonneg (mul_nonneg hH nn) lp)).trans_eq (by unfold L; ring)
  have a : M ≤ L*‖v‖ + H*L^2*M := by
    have c := norm_sub_norm_le (y m) ((m-a) • v)
    rw [norm_smul,Real.norm_eq_abs] at c
    have l : |m-a| * ‖v‖ ≤ L * ‖v‖ :=
      mul_le_mul_of_nonneg_right (length_le hm) (norm_nonneg _)
    change M - |m-a| * ‖v‖ ≤ _ at c
    linarith [dev m hm]
  exact algebra hr nn short a (dev b right_mem_uIcc)

theorem separation (hH : 0 ≤ H) (hr : 0 ≤ r) (short : (1+r)*(H*|b-a|^2) ≤ r)
    (hy : ContinuousOn y (uIcc a b)) (hu : ContinuousOn u (uIcc a b))
    (pos : ∀ t ∈ uIcc a b, y t = ∫ s in a..t, u s)
    (vel : ∀ t ∈ uIcc a b, u t - v = ∫ s in a..t, g s)
    (bound : ∀ᵐ t ∂volume.restrict (uIcc a b), ‖g t‖ ≤ H * ‖y t‖) :
    (1-r) * |b-a| * ‖v‖ ≤ ‖y b‖ := by
  have h := separation_error hH hr short hy hu pos vel bound
  have t := norm_sub_le (y b) (y b - (b-a) • v)
  rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs] at t
  linarith

theorem lemma_1_3 (hH : 0 ≤ H) (short : H*|b-a|^2 ≤ 1/4)
    (hy : ContinuousOn y (uIcc a b)) (hu : ContinuousOn u (uIcc a b))
    (pos : ∀ t ∈ uIcc a b, y t = ∫ s in a..t, u s)
    (vel : ∀ t ∈ uIcc a b, u t - v = ∫ s in a..t, g s)
    (bound : ∀ᵐ t ∂volume.restrict (uIcc a b), ‖g t‖ ≤ H * ‖y t‖) :
    (1/2:ℝ) * |b-a| * ‖v‖ ≤ ‖y b‖ := by
  simpa only [show (1:ℝ)-1/2=1/2 by norm_num] using
    separation hH (by norm_num : (0:ℝ) ≤ 1/2) (by linarith) hy hu pos vel bound

end Local
end
end CoulombR12
