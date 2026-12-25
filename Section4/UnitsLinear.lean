import CoulombR3.Section4.InitialWindowTheorem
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


/-- Separate positive dilations of space and velocity. -/
def diag (α β : ℝ) : PhasePoint →L[ℝ] PhasePoint :=
  (α • ContinuousLinearMap.fst ℝ R3 R3).prod (β • ContinuousLinearMap.snd ℝ R3 R3)

lemma diag_apply (α β : ℝ) (z : PhasePoint) : diag α β z = (α • z.1, β • z.2) := rfl
@[simp] lemma dx (α β : ℝ) (z : PhasePoint) : (diag α β z).1 = α • z.1 := rfl
@[simp] lemma dv (α β : ℝ) (z : PhasePoint) : (diag α β z).2 = β • z.2 := rfl

lemma diag_mul (α β γ θ : ℝ) (z : PhasePoint) :
    diag α β (diag γ θ z) = diag (α*γ) (β*θ) z := by
  simp only [diag_apply,smul_smul]

lemma diag_back (hp : 0 < α) (hq : 0 < β) (z : PhasePoint) :
    diag α⁻¹ β⁻¹ (diag α β z) = z := by
  rw [diag_mul,inv_mul_cancel₀ hp.ne',inv_mul_cancel₀ hq.ne']
  simp [diag_apply]

lemma diag_forth (hp : 0 < α) (hq : 0 < β) (z : PhasePoint) :
    diag α β (diag α⁻¹ β⁻¹ z) = z := by
  rw [diag_mul,mul_inv_cancel₀ hp.ne',mul_inv_cancel₀ hq.ne']
  simp [diag_apply]

lemma diag_homeo (hp : 0 < α) (hq : 0 < β) : IsHomeomorph (diag α β) := by
  let e : PhasePoint ≃ₜ PhasePoint :=
    { toFun := diag α β
      invFun := diag α⁻¹ β⁻¹
      left_inv := diag_back hp hq
      right_inv := diag_forth hp hq
      continuous_toFun := (diag _ _).continuous
      continuous_invFun := (diag _ _).continuous }
  exact e.isHomeomorph

lemma diag_norm (hp : 0 ≤ α) (hq : 0 ≤ β) (z : PhasePoint) :
    ‖diag α β z‖ ≤ max α β * ‖z‖ := by
  rw [Prod.norm_def,dx,dv,norm_smul,norm_smul,Real.norm_of_nonneg hp,Real.norm_of_nonneg hq]
  exact max_le (mul_le_mul (le_max_left ..) (norm_fst_le _) (norm_nonneg _)
    (hp.trans (le_max_left ..))) (mul_le_mul (le_max_right ..) (norm_snd_le _) (norm_nonneg _)
      (hq.trans (le_max_right ..)))

/-- The particle scaling with clock factor b³. -/
def phase (b : ℝ) := diag (b^2)⁻¹ b

lemma phase_apply (b : ℝ) (z : PhasePoint) :
    phase b z = ((b^2)⁻¹ • z.1,b • z.2) := rfl

lemma cancel (bp : 0 < b) (z : PhasePoint) : phase b⁻¹ (phase b z) = z := by
  unfold phase
  rw [inv_pow]
  exact diag_back (by positivity) bp z

lemma undo (bp : 0 < b) (z : PhasePoint) : phase b (phase b⁻¹ z) = z := by
  simpa using cancel (inv_pos.mpr bp) z

lemma phase_mul (a b : ℝ) (z : PhasePoint) : phase a (phase b z) = phase (a*b) z := by
  rw [phase,phase,phase,diag_mul,mul_pow,mul_inv]

def stretch (b : ℝ) := max (b^2)⁻¹ b

lemma stretch_pos (bp : 0 < b) : 0 < stretch b := bp.trans_le (le_max_right ..)

lemma phase_norm (bp : 0 < b) (z : PhasePoint) :
    ‖phase b z‖ ≤ stretch b*‖z‖ := diag_norm (by positivity) bp.le _

end
end CoulombR3.Section4.Units
