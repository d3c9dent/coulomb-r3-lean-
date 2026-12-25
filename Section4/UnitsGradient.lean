import CoulombR3.Section4.UnitsField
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


lemma gradient_phase (P : ClassicalDensity T) (bp : 0 < b) (ht : b^3*t ∈ Icc 0 T) (x : R3) :
    HasFDerivAt (selfField (scaled b P.f) t) (b^6 • P.J (b^3*t) (b^2 • x)) x := by
  have g : HasFDerivAt (fun y : R3 => b^2 • y)
      (b^2 • ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id (𝕜:=ℝ) x).fun_const_smul (b^2)
  have a := ((P.de _ ht _).comp x g).fun_const_smul (b^4)
  rw [show selfField (scaled b P.f) t =
    fun y => b^4 • selfField P.f (b^3*t) (b^2 • y) from funext (field_scaled bp P.f t)]
  have e : (P.J (b^3*t) (b^2 • x)).comp (b^2 • ContinuousLinearMap.id ℝ R3) =
      b^2 • P.J (b^3*t) (b^2 • x) := by
    apply ContinuousLinearMap.ext
    intro y
    exact map_smul (P.J (b^3*t) (b^2 • x)) (b^2) y
  rw [e,smul_smul,show b^4*b^2 = b^6 by ring] at a
  exact a

lemma gradient_size (P : ClassicalDensity T) (bp : 0 < b)
    (ht : b^3*t ∈ Icc 0 T) (x : R3) :
    ‖fderiv ℝ (selfField (scaled b P.f) t) x‖ = b^6 * ‖P.J (b^3*t) (b^2 • x)‖ := by
  rw [(gradient_phase P bp ht x).fderiv,norm_smul,Real.norm_of_nonneg (by positivity)]

theorem gradient_sup (P : ClassicalDensity T) (bp : 0 < b) (ht : b^3*t ∈ Icc 0 T) :
    Tower.gradient (scaled b P.f) t = b^6 * P.D₀ (b^3*t) := by
  have e (x : R3) : ‖fderiv ℝ (selfField (scaled b P.f) t) x‖ ≤ b^6 * P.D₀ (b^3*t) := by
    rw [gradient_size P bp ht]
    exact mul_le_mul_of_nonneg_left (P.bd _ ht _) (by positivity)
  apply le_antisymm (ciSup_le e)
  have a : BddAbove (range fun x => ‖fderiv ℝ (selfField (scaled b P.f) t) x‖) :=
    ⟨_,by rintro _ ⟨x,rfl⟩; exact e x⟩
  rw [P.d_eq _ ht,mul_comm,← le_div_iff₀ (show 0 < b^6 by positivity)]
  refine ciSup_le fun x => (le_div_iff₀ (by positivity)).mpr ?_
  have v := le_ciSup a ((b^2)⁻¹ • x)
  rw [gradient_size P bp ht,smul_inv_smul₀ (pow_ne_zero 2 bp.ne'),mul_comm] at v
  exact v

end
end CoulombR3.Section4.Units
