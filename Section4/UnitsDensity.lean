import CoulombR3.Section4.UnitsLinear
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


def jac (α β : ℝ) := (α^3)⁻¹ * (β^3)⁻¹
lemma jac_pos (hp : 0 < α) (hq : 0 < β) : 0 < jac α β := by unfold jac; positivity

lemma volume_diag (hp : 0 < α) (hq : 0 < β) :
    (volume : Measure PhasePoint).map (diag α β) = ENNReal.ofReal (jac α β) • volume := by
  change Measure.map (Prod.map (fun x : R3 => α • x) (fun v : R3 => β • v))
    (volume.prod volume) = _ • (volume.prod volume)
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_addHaar_smul _ hp.ne',Measure.map_addHaar_smul _ hq.ne',
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    show Module.finrank ℝ R3 = 3 by simp [R3] ]
  simp only [jac,abs_of_pos (show 0 < (α^3)⁻¹ by positivity),
    abs_of_pos (show 0 < (β^3)⁻¹ by positivity),ENNReal.ofReal_mul (by positivity : 0 ≤ (α^3)⁻¹)]

def push (α β : ℝ) (g : PhasePoint → ℝ) (z : PhasePoint) :=
  jac α β * g (diag α⁻¹ β⁻¹ z)

theorem push_law (hp : 0 < α) (hq : 0 < β) (m : Measurable g) :
    MeasurePreserving (diag α β) (phaseDensity g) (phaseDensity (push α β g)) := by
  have md := (diag α β).continuous.measurable
  refine ⟨md,?_⟩
  ext A hA
  let f (z : PhasePoint) := ENNReal.ofReal (g (diag α⁻¹ β⁻¹ z))
  have mf : Measurable f := (m.comp (diag _ _).continuous.measurable).ennreal_ofReal
  have e := lintegral_map (μ:=volume) (mf.indicator hA) md
  rw [volume_diag hp hq,lintegral_smul_measure,lintegral_indicator hA] at e
  rw [Measure.map_apply md hA,phaseDensity,phaseDensity,withDensity_apply _ (md hA),
    withDensity_apply _ hA,← lintegral_indicator (md hA)]
  simp_rw [push,ENNReal.ofReal_mul (jac_pos hp hq).le]
  rw [lintegral_const_mul _ mf,← smul_eq_mul,e]
  apply lintegral_congr
  intro z
  by_cases u : diag α β z ∈ A
  · rw [indicator_of_mem u,indicator_of_mem (show z ∈ diag α β ⁻¹' A from u)]
    simp only [f,diag_back hp hq]
  rw [indicator_of_notMem u,indicator_of_notMem (show z ∉ diag α β ⁻¹' A from u)]

end
end CoulombR3.Section4.Units
