import CoulombR3.Section4.UnitsDensity
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Units
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField MeanField.Evolution
open Quadratic Averages
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {Q : ClassicalDensity S}
  {F : Evolution T} {G : Evolution S} {ρ σ : Measure PhasePoint} {x₀ y₀ : R3}
  {α β γ θ : ℝ} {g : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}


def changeInitial (I : Initial) (hp : 0 < α) (hq : 0 < β) : Initial where
  p := push α β I.p
  compact := by
    have h := I.compact.comp_isClosedEmbedding
      (diag_homeo (inv_pos.mpr hp) (inv_pos.mpr hq)).isClosedEmbedding
    exact h.mono (fun z hz he => hz (by rw [push,show I.p (diag α⁻¹ β⁻¹ z) = 0 from he,mul_zero]))
  smooth := contDiff_const.mul (I.smooth.comp (diag _ _).contDiff)
  nn := fun z => mul_nonneg (jac_pos hp hq).le (I.nn _)
  prob := by
    have h := push_law hp hq I.smooth.continuous.measurable
    rw [← h.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr I.prob

lemma change_law (I : Initial) (hp : 0 < α) (hq : 0 < β) :
    MeasurePreserving (diag α β) (phaseDensity I.p) (phaseDensity (changeInitial I hp hq).p) :=
  push_law hp hq I.smooth.continuous.measurable

def density (b : ℝ) (g : PhasePoint → ℝ) (z : PhasePoint) :=
  b^3 * g (phase b⁻¹ z)

lemma clock_jac (bp : 0 < b) : jac (b^2)⁻¹ b = b^3 := by
  unfold jac
  field_simp

lemma clock_density (bp : 0 < b) (g : PhasePoint → ℝ) :
    push (b^2)⁻¹ b g = density b g := by
  funext z
  rw [push,clock_jac bp,density,phase,inv_pow]

lemma density_law (bp : 0 < b) (m : Measurable g) :
    MeasurePreserving (phase b) (phaseDensity g) (phaseDensity (density b g)) := by
  rw [← clock_density bp]
  exact push_law (by positivity) bp m

lemma density_cancel (bp : 0 < b) (g : PhasePoint → ℝ) :
    density b⁻¹ (density b g) = g := by
  funext z
  rw [density,density,inv_inv,cancel bp,inv_pow,inv_mul_cancel_left₀ (by positivity)]

def scaled (b : ℝ) (f : ℝ → PhasePoint → ℝ) (t : ℝ) := density b (f (b^3*t))

lemma scaled_cancel (bp : 0 < b) (f : ℝ → PhasePoint → ℝ) :
    scaled b⁻¹ (scaled b f) = f := by
  funext t
  rw [scaled,scaled,inv_pow,mul_inv_cancel_left₀ (by positivity),density_cancel bp]

lemma volume_phase (bp : 0 < b) :
    (volume : Measure PhasePoint).map (phase b) = ENNReal.ofReal (b^3) • volume := by
  rw [← clock_jac bp]
  exact volume_diag (by positivity) bp

end
end CoulombR3.Section4.Units
