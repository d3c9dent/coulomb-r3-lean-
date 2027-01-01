import CoulombR12.SupportDetails.Persistence

/-! All positive tolerances, with time integrated and with time existentially quantified. The constants are uniform down to zero relative velocity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.SupportDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open Statement Returns
open ElasticRank (pack)
variable {T a b p d R : ℝ} {P : Density T} {Q : Tower.First T}
    {x v w y : R3} {K : Set PhasePoint} {A : Seed}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
attribute [local irreducible] Density.move

theorem finite {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : ℝ → Set Ω) (k : ℕ)
    (h : ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ p : ℝ, 0 < p → p ≤ δ →
      μ.real (A p) ≤ C * p^k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 < p → μ.real (A p) ≤ C * p^k := by
  obtain ⟨δ,C,dp,cn,b⟩ := h
  let D := μ.real univ / δ^k
  have dn : 0 ≤ D := div_nonneg measureReal_nonneg (by positivity)
  refine ⟨max C D,cn.trans (le_max_left ..),?_⟩
  intro p pp
  rcases le_total p δ with hp|hp
  · exact (b p pp hp).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  calc
    _ ≤ μ.real univ := measureReal_mono (subset_univ _)
    _ = D * δ^k := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul (le_max_right ..) (pow_le_pow_left₀ dp.le hp k) (by positivity)
      (dn.trans (le_max_right ..))

def integrated (P : Density T) (K : Set PhasePoint) (R d p : ℝ) : Set Test :=
  pack ⁻¹' ElasticRank.trial P K R d p

theorem square (P : Density T) (tn : 0 ≤ T) (m : IsClosed K)
    (h : Secants.Two P K) (l : ElasticRank.Later P K) (R : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 < p →
      (tests T R d).real (integrated P K R d p) ≤ C * p^2 := by
  apply finite
  obtain ⟨δ,C,dp,cn,b⟩ := ElasticRank.all_dates P tn m h l R hd
  exact ⟨δ,C,dp,cn,fun p pp => b p pp.le⟩

theorem linear (P : Density T) (tn : 0 ≤ T) (m : IsClosed K)
    (h : Secants.Two P K) (l : ElasticRank.Later P K) (hr : 0 < R) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 < p →
      (seeds T R).real (visits P K R d p) ≤ C * p := by
  suffices ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 < p →
      (seeds T R).real (visits P K R d p) ≤ C * p^(1:ℕ) by simpa only [pow_one]
  apply finite
  obtain ⟨C,cn,b⟩ := square P tn m h l R (half_pos hd)
  have y := duration_pos P tn hr hd
  refine ⟨1,4*C/duration P R d,one_pos,by positivity,?_⟩
  intro p hp hu
  apply le_of_mul_le_mul_left _ (mul_pos y hp)
  exact ((persistence P tn m hr hd hp hu).trans (b (2*p) (by positivity))).trans_eq
    (by rw [pow_one];field_simp;ring)

end
end CoulombR12.SupportDetails
