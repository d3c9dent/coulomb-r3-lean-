import CoulombR12.Fan.Present
import CoulombR12.EncounterMoment.Total

/-! An edge missing the inner threshold on the whole prefix, including the auxiliary negative times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Fan
variable {N K c s p Q τ a b L R C A B D d x y z : ℝ}
set_option synthInstance.maxSize 8192

open EncounterMoment
variable {k : ℕ} {P : TestGroup k} {i j : Fin k} {T : ℝ}

lemma support (P : TestGroup k) (i j : Fin k) (T a A : ℝ) :
    ∀ᵐ t ∂P.pulseWeightMeasure i j T a A, max t 0 ∈ Icc 0 P.t₁ := by
  apply Measure.ae_smul_measure
  rw [pulseTimeMeasure,ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
    rw [max_eq_right h.2]
    exact left_mem_Icc.mpr (duration P)
  · apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    exact ⟨le_max_right ..,max_le h.2 (duration P)⟩

lemma weight_of_miss (ij : P.sim i j) (tp : 0 < T) (st : P.t₁ ≤ T)
    (ap : 0 < a) (hp : 0 < A) (bp : 0 < b)
    (miss : ∀ t ∈ Icc 0 P.t₁, b ≤ P.r i j t * P.qScale i j t) :
    P.totalWeight i j T A ≤ (b^2)⁻¹ * (moment P i j T a A).toReal := by
  have fin : moment P i j T a A ≠ ⊤ := by
    rw [product ij tp ap hp]
    exact ENNReal.ofReal_ne_top
  have low : ENNReal.ofReal (b^2) * (P.pulseWeightMeasure i j T a A) univ ≤
      moment P i j T a A := by
    rw [←lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [support P i j T a A] with t h
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ bp.le (miss _ h) 2)
  have bound := ENNReal.toReal_mono fin low
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ← Measure.real,
    P.pulseWeightMeasure_real_univ i j P.ht₀ ij (positive_r ij) tp ap hp P.hN3 st] at bound
  exact (le_inv_mul_iff₀ (by positivity : 0 < b^2)).mpr bound

end
end CoulombR12.PathDetails
