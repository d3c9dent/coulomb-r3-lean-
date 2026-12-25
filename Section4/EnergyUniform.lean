import CoulombR3.Section4.EnergyHolder
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}


lemma split_event [IsProbabilityMeasure μ] {f : X → ℝ} (hf : AEMeasurable f μ)
    (hp : 0 < p) (hpq : p < b) (i : Integrable (fun x => ‖f x‖^b) μ)
    (bd : (∫ x, ‖f x‖ ^ b ∂μ) ≤ C) {s : Set X} (hs : MeasurableSet s)
    (ud : 0 ≤ d) (good : ∀ᵐ x ∂μ, x ∈ s → ‖f x‖ ≤ d) :
    (∫ x, ‖f x‖ ^ p ∂μ) ≤ d^p + C^(p/b) * μ.real sᶜ ^ (1-p/b) := by
  have a := integrable_norm_rpow_of_le hf.aestronglyMeasurable hp.le (hp.trans hpq).le hpq.le i
  rw [←integral_add_compl hs a]
  refine add_le_add ?_ (restricted_power hf hp hpq i bd sᶜ)
  apply (integral_mono_ae a.restrict (integrable_const (d^p)) ?_).trans
  · exact int_const_le (μ:=μ.restrict s) (by
      rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter]
      exact measureReal_le_one) (Real.rpow_nonneg ud _)
  filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae good] with x hx b
  exact Real.rpow_le_rpow (norm_nonneg _) (b hx) hp.le

lemma lp_integral {f : X → ℝ} (m : AEMeasurable f μ) (hp : 0 < p)
    (i : Integrable (fun x => ‖f x‖ ^ p) μ) :
    eLpNorm f (ENNReal.ofReal p) μ =
      ENNReal.ofReal ((∫ x, ‖f x‖ ^ p ∂μ) ^ (1/p)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    m.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,←ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
    ofReal_integral_eq_lintegral_ofReal i
      (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)]
  congr 1
  apply lintegral_congr
  intro x
  rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,Real.eNorm_eq_ofReal_abs,
    Real.norm_eq_abs]

lemma zero_power {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) (hp : 0 < p) :
    Tendsto (fun n => f n ^ p) atTop (𝓝 0) := by
  simpa only [Real.zero_rpow hp.ne'] using (h.rpow_const (Or.inr hp.le))

lemma decay_power (h : b < 0) : Tendsto (fun n : ℕ => (n:ℝ)^b) atTop (𝓝 0) := by
  simpa only [neg_neg,Function.comp_def] using
    ((tendsto_rpow_neg_atTop (neg_pos.mpr h)).comp tendsto_natCast_atTop_atTop)

end
end CoulombR3.Section4.Energy
