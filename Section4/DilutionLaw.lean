import CoulombR3.Section4.DilutionBounds
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Dilution
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField InitialWindow CoulombR3.Section4.Units
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I J : Initial} {P : ClassicalDensity T} {A M H V F : ℝ} {u₀ v₀ : R3}
  {g : PhasePoint → ℝ} {L₀ : PhasePoint → PhasePoint →L[ℝ] ℝ} {α β : ℝ}


open Averages

/-- The arbitrary extension at nonpositive R only serves to state the
limit at infinity. Every physical assertion uses positive R. -/
def dilute (I : Initial) (R : ℝ) : Initial :=
  if hp : 0 < R then changeInitial I hp zero_lt_one else I

lemma dilute_eq (I : Initial) (hp : 0 < R) :
    dilute I R = changeInitial I hp zero_lt_one := dite_eq_left hp

lemma dilute_formula (I : Initial) (hp : 0 < R) (x v : R3) :
    (dilute I R).p (x,v) = (R^3)⁻¹ * I.p (R⁻¹ • x,v) := by
  rw [dilute_eq I hp]
  simp [changeInitial,push,jac,Units.diag_apply]

lemma dilute_law (I : Initial) (hp : 0 < R) :
    MeasurePreserving (diag R 1) (phaseDensity I.p) (phaseDensity (dilute I R).p) := by
  rw [dilute_eq I hp]
  exact change_law I hp zero_lt_one

lemma velocity_law (I : Initial) (hp : 0 < R) :
    (phaseDensity (dilute I R).p).map Prod.snd = (phaseDensity I.p).map Prod.snd := by
  have m := dilute_law I hp
  rw [← m.map_eq,Measure.map_map measurable_snd m.measurable]
  rw [show Prod.snd ∘ diag R 1 = (Prod.snd : PhasePoint → R3) by
    funext z; simp [Units.diag_apply] ]

lemma product_law (I : Initial) (hp : 0 < R) (n : ℕ) :
    MeasurePreserving (fun x : State n => fun i => (R • (x i).1, (x i).2))
      (copies (phaseDensity I.p) n) (copies (phaseDensity (dilute I R).p) n) := by
  have a := I.prob
  have b := (dilute I R).prob
  have m := measurePreserving_pi (fun _ : Fin n => phaseDensity I.p)
    (fun _ => phaseDensity (dilute I R).p) (f:=fun _ => diag R 1) (fun _ => dilute_law I hp)
  simpa only [Units.diag_apply,one_smul] using m

/-- The scaled initial datum in the proof of the dilution remark. -/
def transformed (I : Initial) (bp : 0 < b) (R : ℝ) :=
  changeInitial (dilute I R) (show 0 < (b^2)⁻¹ by positivity) bp

lemma transformed_eq (I : Initial) (bp : 0 < b) (R : ℝ) :
    (transformed I bp R).p = Units.density b (dilute I R).p :=
  clock_density bp _

lemma transformed_formula (I : Initial) (ap : 0 < a) (hp : 0 < R) (x v : R3) :
    (transformed I (third_pos ap) R).p (x,v) =
      a * (R^3)⁻¹ * I.p ((a^((2:ℝ)/3)/R) • x, a^(-(1/3:ℝ)) • v) := by
  rw [transformed_eq,Units.density,cube_third ap,phase_inverse (third_pos ap),square_third ap]
  simp only [dilute_formula I hp,Real.rpow_neg ap.le,smul_smul,inv_mul_eq_div,mul_assoc,third]

end
end CoulombR3.Section4.Dilution
