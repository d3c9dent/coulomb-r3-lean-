import CoulombR3.Section4.UnitsGradient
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


/-- The exact invariance in (admissible), with ordinary time units on
the right. No smallness estimate has been used. -/
theorem budget_invariant (P : ClassicalDensity T) (h : Clock b T S) :
    (∫ t in Icc 0 S, t*Tower.gradient (scaled b P.f) t) =
      ∫ t in Icc 0 T, t*P.D₀ t := by
  have r : EqOn (fun t => t*Tower.gradient (scaled b P.f) t)
      (fun t => b^3*((b^3*t)*P.D₀ (b^3*t))) (Icc 0 S) := by
    intro t ht
    dsimp only
    rw [gradient_sup P h.pos (h.mem ht)]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc r,integral_const_mul,
    integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h.stop.le,← intervalIntegral.integral_of_le h.start.le]
  exact h.integral (fun t => t*P.D₀ t)

def timePhase (b : ℝ) : (ℝ × PhasePoint) →L[ℝ] (ℝ × PhasePoint) :=
  (b^3 • ContinuousLinearMap.fst ℝ ℝ PhasePoint).prod
    ((phase b⁻¹).comp (ContinuousLinearMap.snd ℝ ℝ PhasePoint))

lemma timePhase_apply (b t : ℝ) (z : PhasePoint) :
    timePhase b (t,z) = (b^3*t,phase b⁻¹ z) := rfl

lemma timePhase_mem (h : Clock b T S) :
    MapsTo (timePhase b) (Icc 0 S ×ˢ univ) (Icc 0 T ×ˢ univ) :=
  fun _ ht => ⟨h.mem ht.1,trivial⟩

lemma differential (bp : 0 < b) (f : ℝ → PhasePoint → ℝ) (t : ℝ) (z : PhasePoint) :
    timePhase b (1,z.2,selfField (scaled b f) t z.1) =
      b^3 • ((1:ℝ),(phase b⁻¹ z).2,selfField f (b^3*t) (phase b⁻¹ z).1) := by
  rw [timePhase_apply,field_scaled bp,phase_inverse bp,phase_inverse bp]
  simp only [Prod.smul_mk,smul_eq_mul,mul_one,smul_smul]
  rw [show b^3*b⁻¹ = b^2 by field_simp,show b⁻¹*b^4 = b^3 by field_simp]

def fullD (P : ClassicalDensity T) (b t : ℝ) (z : PhasePoint) :=
  b^3 • (P.df (b^3*t) (phase b⁻¹ z)).comp (timePhase b)

lemma fullD_derivative (P : ClassicalDensity T) (h : Clock b T S)
    (ht : t ∈ Ioo 0 S) (z : PhasePoint) :
    HasFDerivAt (uncurry (scaled b P.f)) (fullD P b t z) (t,z) :=
  ((P.derivative _ (h.inner ht) (phase b⁻¹ z)).comp
    (t,z) (timePhase b).hasFDerivAt).fun_const_smul (b^3)

lemma fullD_vlasov (P : ClassicalDensity T) (h : Clock b T S)
    (ht : t ∈ Ioo 0 S) (z : PhasePoint) :
    fullD P b t z (1,z.2,selfField (scaled b P.f) t z.1) = 0 := by
  change b^3 • P.df (b^3*t) (phase b⁻¹ z)
    (timePhase b (1,z.2,selfField (scaled b P.f) t z.1)) = 0
  rw [differential h.pos,map_smul,P.vlasov _ (h.inner ht),smul_zero,smul_zero]

end
end CoulombR3.Section4.Units
