import CoulombR3.Section4.UnitsPaths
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


lemma label_up (F : Evolution T) (h : Clock b T S) (x : State n)
    (i : Fin n) (ht : t ∈ Icc 0 S) :
    (frame F h).label (array b n x) i t ≤ stretch b * F.label x i (b^3*t) := by
  rw [label,label,runs h.pos _ ht.1,entry,entry,frame_curve]
  simp only [phase_apply,← smul_sub,norm_smul,Real.norm_of_nonneg h.pos.le,
    Real.norm_of_nonneg (show 0 ≤ (b^2)⁻¹ by positivity)]
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

lemma label_cont (F : Evolution T) (x : State n) (i : Fin n) :
    ContinuousOn (fun t => F.label x i t ^ 2) (Icc 0 T) := by
  have a := Marginal.run_on x i T
  have c : Continuous (fun r => F.Φ r (x i)) :=
    F.joint.comp (continuous_id.prodMk continuous_const)
  exact (((a.fst.sub c.fst.continuousOn).norm.add
    (a.snd.sub c.snd.continuousOn).norm).pow 2)

lemma mse_up (F : Evolution T) (h : Clock b T S) (x : State n) :
    (frame F h).mse (array b n x) ≤ stretch b ^ 2 * F.mse x := by
  unfold mse
  rw [← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (Nat.cast_nonneg n)
  intro i _
  apply Energy.sup_le h.stop.le
  intro t ht
  refine (pow_le_pow_left₀ (by unfold label; positivity) (label_up F h x i ht) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (Energy.at_le_sup (label_cont F x i) (h.mem ht))
    (sq_nonneg _)

/-- The two leading constants equal one in Theorem A. They are recovered
after the change of units by reserving part of the exponent. -/
def largeEnough (b ε η : ℝ) (n : ℕ) :=
  stretch b^2*(n:ℝ)^(-1+ε) ≤ (n:ℝ)^(-1+η) ∧
    b^2*(n:ℝ)^(-(1/2:ℝ)+ε) ≤ (n:ℝ)^(-(1/2:ℝ)+η)

lemma eventually_large (b : ℝ) (l : ε < η) : ∀ᶠ n in atTop, largeEnough b ε η n :=
  (Energy.absorb_power (stretch b^2) (add_lt_add_right l (-1))).and
    (Energy.absorb_power (b^2) (add_lt_add_right l (-(1/2:ℝ))))

end
end CoulombR3.Section4.Units
