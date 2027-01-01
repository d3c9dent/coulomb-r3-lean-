import CoulombR12.Outer.Window

/-! Central physical measure before any graph reweighting. For a short prefix the entire initial extension fits into a fixed multiple of the duration. -/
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

theorem passage (hT : 0 < T) (hA : 0 < A₀) (hn : 3 ≤ P.N) (hs : F.h ≤ P.t₁)
    (m : MeasurableSet E) (sub : ∀ t ∈ Icc (0:ℝ) P.t₁, |t-F.tau| ≤ F.h → t ∈ E) :
    (A₀*Real.log P.N)⁻¹ * (((8*F.C^3)*F.qFactor)⁻¹*F.Wscale) ≤
      (P.pulseWeightMeasure i j T Tbar A₀).real E := by
  have l := log_pos_of_three_le hn
  have d : 0 ≤ (A₀*Real.log P.N)⁻¹ := by positivity
  have g := P.pulseWeightDensity_continuousOn i j F.h0 F.hsim F.hsep T
  have h : E ∩ Ioc 0 P.t₁ ⊆ Icc 0 P.t₁ := inter_subset_right.trans Ioc_subset_Icc_self
  rw [Measure.real,GroupSystem.pulseWeightMeasure,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal d,← Measure.real,pulseTimeMeasure_real_apply m
      (fun t ht => P.pulseWeightDensity_nonneg i j ht F.hsep hT hn) g]
  apply mul_le_mul_of_nonneg_left _ d
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (le_max_right _ _) measureReal_nonneg))
  apply (lower_singular F hs m sub).trans
  apply setIntegral_mono_on (F.singular_integrable.mono_set h)
    ((g.integrableOn_compact isCompact_Icc).mono_set h) (m.inter measurableSet_Ioc)
  intro t _
  rw [GroupSystem.pulseWeightDensity,F.singular_eq]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity [P.hN,blockLen_pos hT hn]))
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv]; ring)

theorem full_prefix (hs : P.t₁ ≤ F.h) (Tbar : ℝ) :
    Icc (-P.pulseInitialWindow i j Tbar) P.t₁ ⊆
      {t | |t-F.tau| ≤ (1+2*F.C*F.Cq)*F.h} := by
  have ha := F.htau.1
  have h0 : (0 : ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl, ha.trans F.htau.2⟩
  have hr : P.r i j 0 ≤ F.C * (F.p + F.Q * F.tau) := by
    simpa only [Profile.p, zero_sub, abs_neg, abs_of_nonneg ha] using
      (show P.r i j 0 ≤ F.C * (F.p + F.Q * |0-F.tau|) from F.upper 0 h0)
  have hq := (F.hq 0 h0).1
  have hQ := F.hQ
  have hp := F.p_pos
  have hC := F.hC
  have hCq := zero_lt_one.trans_le F.hCq
  have b : P.pulseInitialWindow i j Tbar ≤ F.C * F.Cq * (F.h + F.tau) := by
    refine (min_le_right ..).trans ((div_le_div₀ (by positivity : 0 ≤ F.C * (F.p + F.Q * F.tau))
      hr (div_pos hQ hCq) hq).trans_eq ?_)
    unfold Profile.h
    field_simp
  have x := mul_le_mul_of_nonneg_left (F.htau.2.trans hs) (mul_pos hC hCq).le
  intro t ht
  change |t-F.tau| ≤ _
  rw [abs_le]
  constructor
  · linarith only [b,x,ht.1,hs,F.htau.2]
  linarith only [ha,ht.2,hs,mul_nonneg (mul_pos hC hCq).le F.h_pos.le]


end
end CoulombR12.Outer
