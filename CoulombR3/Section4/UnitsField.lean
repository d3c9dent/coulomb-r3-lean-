import CoulombR3.Section4.UnitsTime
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


lemma law_at (bp : 0 < b) (m : Measurable (f (b^3*t))) :
    MeasurePreserving (phase b) (phaseDensity (f (b^3*t)))
      (phaseDensity (scaled b f t)) := density_law bp m

lemma scaled_value (bp : 0 < b) (f : ℝ → PhasePoint → ℝ) (t : ℝ) (z : PhasePoint) :
    scaled b f t (phase b z) = b^3 * f (b^3*t) z := by
  rw [scaled,density,cancel bp]

lemma integral_phase {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (bp : 0 < b) (g : PhasePoint → E) :
    (∫ z, g (phase b z)) = b^3 • (∫ z, g z) := by
  rw [← (phase_embed bp).integral_map,volume_phase bp,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

theorem field_phase (bp : 0 < b) (f : ℝ → PhasePoint → ℝ) (t : ℝ) (x : R3) :
    selfField (scaled b f) t ((b^2)⁻¹ • x) = b^4 • selfField f (b^3*t) x := by
  let g (z : PhasePoint) := scaled b f t z • coulombK ((b^2)⁻¹ • x - z.1)
  have e : ∀ z, g (phase b z) = b^3 • (b^4 • (f (b^3*t) z • coulombK (x-z.1))) := by
    intro z
    change scaled b f t (phase b z) • coulombK ((b^2)⁻¹ • x - (b^2)⁻¹ • z.1) = _
    rw [scaled_value bp,← smul_sub,kernel_scale bp,mul_smul,smul_comm (f _ _)]
  have i := integral_phase bp g
  simp_rw [e, integral_smul] at i
  exact (smul_right_injective R3 (pow_ne_zero 3 bp.ne') i).symm

theorem field_scaled (bp : 0 < b) (f : ℝ → PhasePoint → ℝ) (t : ℝ) (x : R3) :
    selfField (scaled b f) t x = b^4 • selfField f (b^3*t) (b^2 • x) := by
  have v := field_phase bp f t (b^2 • x)
  rw [inv_smul_smul₀ (pow_ne_zero 2 bp.ne') x] at v
  exact v

end
end CoulombR3.Section4.Units
