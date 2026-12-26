import CoulombR3.Section4.QuadraticCompare
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Quadratic
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    {f : X → Y → ℝ} {ρ : Measure PhasePoint}

variable [NeZero n] [IsProbabilityMeasure ρ]

lemma assign_diff (v : confined ρ R) (a : ‖x‖ ≤ L) (b : ‖y‖ ≤ L) :
    assign x ρ - assign y ρ ≤ 4*(L+R)*‖x-y‖ := by
  have np : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have e := compare_integrals (x:=x) (y:=y) (g:=fun _ => 4*(L+R)*‖x-y‖) v
    fun i _ h => uniform_sq ((norm_le_pi_norm x i).trans a) ((norm_le_pi_norm y i).trans b)
      h (norm_le_pi_norm (x-y) i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  apply e.trans_eq
  field_simp

lemma assign_abs (v : confined ρ R) (a : ‖x‖ ≤ L) (b : ‖y‖ ≤ L) :
    |assign x ρ - assign y ρ| ≤ 4*(L+R)*‖x-y‖ := by
  have c := assign_diff v b a
  rw [norm_sub_rev] at c
  exact abs_le.mpr ⟨by linarith,assign_diff v a b⟩

lemma assign_cont (v : confined ρ R) :
    Continuous (fun x : State n => assign x ρ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let L := ‖x‖+1
  have l : ‖x‖ < L := lt_add_one _
  have b : ∀ᶠ y in 𝓝 x, ‖y‖ < L := continuous_norm.continuousAt.eventually_lt continuousAt_const l
  have u : Tendsto (fun y => 4*(L+R)*‖y-x‖) (𝓝 x) (𝓝 0) := by
    simpa using (((continuous_id.sub (continuous_const (y:=x))).norm).const_mul
      (4*(L+R))).tendsto x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (b.mono fun y hy => by rw [Real.norm_eq_abs]; exact assign_abs v hy.le l.le) u

lemma assign_bound (v : confined ρ R) (a : ∀ i, ‖x i‖ ≤ L) :
    assign x ρ ≤ 2*(L+R)^2 := by
  have μ := selfPlan (uniform n) ρ
  have d := assign_finite x μ v
  apply (μ.apply (f:=fun i => sq (x i)) (fun _ => sq_nn _) d).trans
  refine le_trans (integral_mono_ae d (integrable_const (2*(L+R)^2)) ?_) ?_
  · filter_upwards [μ.lift_right (show ∀ᵐ z ∂ρ, ‖z‖ ≤ R from v)] with z hz
    exact sq_ball (a z.1) hz
  simp

lemma assign_l2 (v : confined ρ R) :
    MemLp (fun x : State n => assign x ρ) 2 (Averages.copies ρ n) := by
  refine MemLp.of_bound (assign_cont v).measurable.aestronglyMeasurable (2*(R+R)^2) ?_
  filter_upwards [Averages.sample_ae (show ∀ᵐ z ∂ρ, ‖z‖ ≤ R from v) n] with y h
  rw [Real.norm_of_nonneg (assign_nn ..)]
  exact assign_bound v h

end
end CoulombR3.Section4.Quadratic
