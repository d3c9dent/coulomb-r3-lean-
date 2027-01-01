import CoulombR12.Outer.Central

/-! Lower bound on a central passage localized to an arbitrary larger measurable interval. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Outer
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages CoulombR3.Section2.Background
variable {n : ℕ} {P : GroupSystem n} {i j : Fin n} (F : Profile P i j)
    {T Tbar A₀ M : ℝ} {E : Set ℝ}

lemma lower_cubic (hs : F.h ≤ P.t₁) (m : MeasurableSet E)
    (sub : ∀ t ∈ Icc (0:ℝ) P.t₁, |t-F.tau| ≤ F.h → t ∈ E) :
    (8 * F.C ^ 3)⁻¹ * F.Dscale ≤
      ∫ t in E ∩ Icc 0 P.t₁, (P.N * P.r i j t ^ 3)⁻¹ := by
  have hp := F.p_pos
  have hQ := F.hQ
  have hC := F.hC
  have hN := P.hN
  have h := pulse_central_mass F.h_pos F.htau hs
    (f:= E.indicator (fun t => (P.N * P.r i j t ^ 3)⁻¹))
    (F.cubic_integrable.indicator m)
    (fun t z => by simp only [Set.indicator]; split; exact F.cubic_nonneg t z; exact le_rfl)
    (K := (P.N * (2 * F.C * F.p) ^ 3)⁻¹) (fun t ht hdist => by
      rw [Set.indicator_of_mem (sub t ht hdist)]
      have he : F.Q * F.h = F.p := by unfold Profile.h; field_simp
      have hmul := mul_le_mul_of_nonneg_left hdist hQ.le
      have hr : P.r i j t ≤ F.C * (F.p + F.Q * |t - F.tau|) := F.upper t ht
      have hr' : P.r i j t ≤ 2 * F.C * F.p := by
        linarith only [hr, mul_le_mul_of_nonneg_left hmul hC.le, congrArg (F.C * ·) he]
      exact inv_anti₀ (mul_pos hN (pow_pos (F.hsep t ht) 3))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (F.hsep t ht).le hr' 3) hN.le))
  rw [integral_indicator m,Measure.restrict_restrict m] at h
  refine h.trans_eq' ?_
  unfold Profile.h Profile.Dscale
  field_simp
  ring

lemma lower_singular (hs : F.h ≤ P.t₁) (m : MeasurableSet E)
    (sub : ∀ t ∈ Icc (0:ℝ) P.t₁, |t-F.tau| ≤ F.h → t ∈ E) :
    ((8 * F.C ^ 3) * F.qFactor)⁻¹ * F.Wscale ≤
      ∫ t in E ∩ Ioc 0 P.t₁, F.singularDensity t := by
  have l : 1 ≤ F.logFactor := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have h := (F.singular_compare_on _ (m.inter measurableSet_Icc) inter_subset_right).1
  rw [setIntegral_congr_set (EventuallyEqSet.inter .rfl Ioc_ae_eq_Icc)]
  apply le_trans _ h
  apply le_trans _ (mul_le_mul_of_nonneg_left (lower_cubic F hs m sub)
    (show 0 ≤ F.logFactor / F.Q / F.qFactor by positivity [F.logFactor_pos,F.hQ,F.qFactor_pos]))
  rw [F.Dscale_eq]
  have qp := F.hQ
  have cf := F.qFactor_pos
  have cp := F.hC
  have ws := F.Wscale_pos
  field_simp
  linarith


end
end CoulombR12.Outer
