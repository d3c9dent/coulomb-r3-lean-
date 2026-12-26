import CoulombR3.Section4.UnitsDifferential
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


lemma scaled_support (P : ClassicalDensity T) (h : Clock b T S)
    (ht : t ∈ Icc 0 S) (z : PhasePoint) (ne : scaled b P.f t z ≠ 0) :
    ‖z.1‖ + ‖z.2‖ ≤ max 1 (2*stretch b*P.c₀) := by
  have j : P.f (b^3*t) (phase b⁻¹ z) ≠ 0 := fun e => ne (by rw [scaled,density,e,mul_zero])
  have a := P.jet.supp _ (h.mem ht) _ j
  have q := (phase_norm h.pos (phase b⁻¹ z)).trans
    (mul_le_mul_of_nonneg_left a (stretch_pos h.pos).le)
  rw [undo h.pos] at q
  exact le_max_of_le_right (by linarith [norm_fst_le z,norm_snd_le z])

lemma scaled_prob (P : ClassicalDensity T) (h : Clock b T S) :
    IsProbabilityMeasure (phaseDensity (scaled b P.f 0)) := by
  have m := density_law h.pos (P.jet.slice ⟨le_rfl,h.start.le⟩).measurable
  rw [scaled,mul_zero,← m.map_eq]
  exact (Measure.isProbabilityMeasure_map_iff m.measurable.aemeasurable).mpr P.prob

/-- Change of units for compact classical solutions, retaining both orders
of bounded continuous phase derivatives. -/
def rescale (P : ClassicalDensity T) (h : Clock b T S) : ClassicalDensity S where
  f := scaled b P.f
  c₀ := max 1 (2*stretch b*P.c₀)
  cf := cap P b
  hc₀ := le_max_left ..
  hcf := cap_pos P h.pos
  fc := scaled_joint P h
  df := fullD P b
  derivative _ ht := fullD_derivative P h ht
  vlasov _ ht := fullD_vlasov P h ht
  phaseD := dOne P b
  phaseDeriv _ ht := phase_one P h ht
  derivBound _ ht z := (bounds P h ht z).2.1
  nonneg _ ht _ := mul_nonneg h.factor.le (P.nonneg _ (h.mem ht) _)
  bounded _ ht z := (bounds P h ht z).1
  support _ ht := scaled_support P h ht
  prob := scaled_prob P h
  phaseC := joint_one P h
  phaseDD := dTwo P b
  phaseDeriv2 _ ht := phase_two P h ht
  phaseC2 := joint_two P h
  derivBound2 _ ht z := (bounds P h ht z).2.2

lemma clock_budget (P : ClassicalDensity T) (h : Clock b T S) :
    (∫ t in Icc 0 S, t*(rescale P h).D₀ t) = ∫ t in Icc 0 T, t*P.D₀ t :=
  budget_invariant P h

end
end CoulombR3.Section4.Units
