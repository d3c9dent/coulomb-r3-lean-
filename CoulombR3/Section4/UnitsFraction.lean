import CoulombR3.Section4.UnitsFull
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


def third (a : ℝ) := a ^ ((1:ℝ)/3)

lemma third_pos (ap : 0 < a) : 0 < third a := Real.rpow_pos_of_pos ap _

lemma third_pow (ap : 0 < a) (n : ℕ) : third a ^ n = a^((n:ℝ)/3) := by
  rw [third,← Real.rpow_mul_natCast ap.le]
  congr 1
  ring

lemma cube_third (ap : 0 < a) : third a ^ 3 = a := by
  rw [third_pow ap]
  norm_num

lemma square_third (ap : 0 < a) : third a ^ 2 = a^((2:ℝ)/3) := by
  simpa using third_pow ap 2

lemma divide_clock (tp : 0 < T) (ap : 0 < a) : Clock (third a) T (T/a) :=
  ⟨third_pos ap,tp,by rw [cube_third ap,mul_div_cancel₀ _ ap.ne']⟩

lemma scaled_density (ap : 0 < a) (f : ℝ → PhasePoint → ℝ) (t : ℝ) (x v : R3) :
    scaled (third a) f t (x,v) = a * f (a*t)
      (a^((2:ℝ)/3) • x, a^(-(1/3:ℝ)) • v) := by
  rw [scaled,density,cube_third ap,phase_inverse (third_pos ap),square_third ap,Real.rpow_neg ap.le]
  rfl

lemma scaled_field (ap : 0 < a) (f : ℝ → PhasePoint → ℝ) (t : ℝ) (x : R3) :
    selfField (scaled (third a) f) t x =
      a^((4:ℝ)/3) • selfField f (a*t) (a^((2:ℝ)/3) • x) := by
  rw [field_scaled (third_pos ap),cube_third ap,square_third ap,third_pow ap]
  norm_num

lemma scaled_derivative (P : ClassicalDensity T) (ap : 0 < a)
    (ht : a*t ∈ Icc 0 T) (x : R3) :
    HasFDerivAt (selfField (scaled (third a) P.f) t)
      (a^2 • P.J (a*t) (a^((2:ℝ)/3) • x)) x := by
  have d := gradient_phase (t:=t) P (third_pos ap) (by rwa [cube_third ap]) x
  rw [show third a ^ 6 = a ^ 2 by rw [show 6 = 3*2 from rfl,pow_mul,cube_third ap],
    cube_third ap,square_third ap] at d
  exact d

lemma scaled_particles (ap : 0 < a) (x : State n) (i : Fin n) (ht : 0 ≤ t) :
    run (array (third a) n x) t i = (a^(-(2/3:ℝ)) • (run x (a*t) i).1,
      a^((1:ℝ)/3) • (run x (a*t) i).2) := by
  rw [runs (third_pos ap) _ ht,entry,phase_apply,cube_third ap,square_third ap,Real.rpow_neg ap.le]
  rfl

end
end CoulombR3.Section4.Units
