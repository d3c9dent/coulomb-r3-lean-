import CoulombR3.Section4.UnitsInitial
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


/-- A change from the interval [0,T] to [0,S]. -/
structure Clock (b T S : ℝ) : Prop where
  pos : 0 < b
  start : 0 < T
  finish : b^3*S = T

namespace Clock
variable (h : Clock b T S)
include h

lemma factor : 0 < b^3 := pow_pos h.pos _
lemma stop : 0 < S :=
  pos_of_mul_pos_right (h.finish.symm ▸ h.start : 0 < b^3*S) h.factor.le
lemma inverse : Clock b⁻¹ S T := by
  refine ⟨inv_pos.mpr h.pos,h.stop,?_⟩
  rw [← h.finish,inv_pow,inv_mul_cancel_left₀ h.factor.ne']

lemma mem (ht : t ∈ Icc 0 S) : b^3*t ∈ Icc 0 T :=
  ⟨mul_nonneg h.factor.le ht.1,(mul_le_mul_of_nonneg_left ht.2 h.factor.le).trans_eq h.finish⟩

lemma inner (ht : t ∈ Ioo 0 S) : b^3*t ∈ Ioo 0 T :=
  ⟨mul_pos h.factor ht.1,(mul_lt_mul_of_pos_left ht.2 h.factor).trans_eq h.finish⟩

lemma onto : MapsTo (fun t => b^3*t) (Icc 0 S) (Icc 0 T) ∧
    SurjOn (fun t => b^3*t) (Icc 0 S) (Icc 0 T) := by
  refine ⟨fun t ht => h.mem ht,fun t ht => ⟨_,h.inverse.mem ht,?_⟩⟩
  simp only [inv_pow,mul_inv_cancel_left₀ h.factor.ne']

lemma integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    b^3 • (∫ t in (0:ℝ)..S, f (b^3*t)) = ∫ t in (0:ℝ)..T, f t := by
  rw [intervalIntegral.smul_integral_comp_mul_left f,h.finish,mul_zero]
end Clock

lemma phase_embed (bp : 0 < b) : MeasurableEmbedding (phase b) :=
  (diag_homeo (by positivity) bp).isClosedEmbedding.measurableEmbedding

lemma phase_inverse (_bp : 0 < b) (z : PhasePoint) :
    phase b⁻¹ z = (b^2 • z.1,b⁻¹ • z.2) := by
  rw [phase_apply,inv_pow,inv_inv]

lemma kernel_scale (bp : 0 < b) (x : R3) :
    coulombK ((b^2)⁻¹ • x) = b^4 • coulombK x := by
  rw [coulombK,coulombK,norm_smul,Real.norm_of_nonneg (by positivity),smul_smul,smul_smul]
  congr 1
  rw [mul_pow,mul_inv]
  field_simp

end
end CoulombR3.Section4.Units
