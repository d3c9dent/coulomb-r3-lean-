import CoulombR3.Section4.UnitsMoments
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


/-- The actual time integral in (strong), evaluated at the particle location. -/
def remaining (F : Evolution T) (x : State n) (i : Fin n) (t : ℝ) : R3 :=
  ∫ u in (0:ℝ)..t, ((Particles.rhs (run x u) i).2 - selfField F.f u (run x u i).1)

lemma remaining_eq (B : ExtendedBackground) (jnt : Continuous (uncurry B.Φ))
    (x : State n) (i : Fin n) (ht : t ∈ Icc 0 B.T) :
    remaining (ofBackground B jnt) x i t = Rates.residual B x i t := by
  apply intervalIntegral.integral_congr_Ioo_of_le ht.1
  intro u hu
  exact congrArg (fun z => (Particles.rhs (run x u) i).2 - z)
    (B.hE_self u ⟨hu.1.le,hu.2.le.trans ht.2⟩ _).2.symm

lemma impulse_scale (F : Evolution T) (h : Clock b T S) (x : State n)
    (i : Fin n) (ht : 0 ≤ t) :
    remaining (frame F h) (array b n x) i t = b • remaining F x i (b^3*t) := by
  let g (u : ℝ) := (Particles.rhs (run x u) i).2 - selfField F.f u (run x u i).1
  have a := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=t) g (b^3)
  rw [mul_zero] at a
  unfold remaining
  rw [← a,← intervalIntegral.integral_smul,← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr_Ioo_of_le ht
  intro u hu
  dsimp only
  rw [runs h.pos x hu.1.le,← array_rhs h.pos,Pi.smul_apply,entry,entry,Prod.smul_snd]
  change b^3 • b • _ - selfField (scaled b F.f) u ((b^2)⁻¹ • _) = b • b^3 • g (b^3*u)
  rw [field_phase h.pos,smul_smul,smul_smul,show b^3*b=b^4 by ring,show b*b^3=b^4 by ring]
  exact (smul_sub _ _ _).symm

def strongError (F : Evolution T) (x : State n) (i : Fin n) :=
  bulkSupOn (fun t => F.label x i t + ‖remaining F x i t‖) T

lemma strong_up (B : ExtendedBackground) (jnt : Continuous (uncurry B.Φ))
    (h : Clock b B.T S) (p : Rates.Good B C c ε x) (i : Fin n) :
    let H := frame (ofBackground B jnt) h
    0 ≤ strongError H (array b n x) i ∧
    strongError H (array b n x) i ≤ stretch b * Rates.error B x i := by
  let F := ofBackground B jnt
  let f (t : ℝ) := (frame F h).label (array b n x) i t +
    ‖remaining (frame F h) (array b n x) i t‖
  have cap : ∀ t ∈ Icc 0 S, f t ≤ stretch b * Rates.error B x i := by
    intro t ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.sup _ _ (h.mem ht)) (stretch_pos h.pos).le)
    rw [Rates.atTime,← remaining_eq B jnt x i (h.mem ht),mul_add]
    unfold f
    refine add_le_add (label_up F h x i ht) ?_
    rw [impulse_scale F h x i ht.1,norm_smul,Real.norm_of_nonneg h.pos.le]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)
  have bd : BddAbove (f '' Icc 0 S) := ⟨_,by rintro _ ⟨t,ht,rfl⟩; exact cap _ ht⟩
  refine ⟨le_trans ?_ (le_csSup bd ⟨0,⟨le_rfl,h.stop.le⟩,rfl⟩),Energy.sup_le h.stop.le cap⟩
  dsimp only [label]
  positivity

theorem strong_average (B : ExtendedBackground) (jnt : Continuous (uncurry B.Φ))
    (h : Clock b B.T S) (p : Rates.Good B C c ε x) (a : largeEnough b ε η n) :
    (∑ i, strongError (frame (ofBackground B jnt) h) (array b n x) i ^ 2) / n ≤
      (n:ℝ)^(-1+η) := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left p.strong (sq_nonneg _)).trans a.1)
  rw [← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨p₀,q⟩ := strong_up B jnt h p i
  rw [← mul_pow]
  exact pow_le_pow_left₀ p₀ q 2

end
end CoulombR3.Section4.Units
