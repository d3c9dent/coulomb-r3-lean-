import CoulombR3.Section4.InitialWindowExterior
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.InitialWindow
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField Metric
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {A M H V F : ℝ} {u₀ v₀ : R3}
  {g : PhasePoint → ℝ} {L₀ : PhasePoint → PhasePoint →L[ℝ] ℝ}


variable {f : R3 → R3}

lemma outside_int (c : ∀ x ≠ 0, ContinuousAt f x) (b : HasCompactSupport f) :
    IntegrableOn f outsideBall := by
  let K := tsupport f ∩ {x | 1 ≤ ‖x‖}
  have k : IsCompact K := IsCompact.inter_right b (isClosed_le continuous_const continuous_norm)
  have v : ContinuousOn f K :=
    fun x hx => (c x (norm_pos_iff.mp (zero_lt_one.trans_le hx.2))).continuousWithinAt
  have w := (v.integrableOn_compact k (μ:=volume)).integrable_indicator k.measurableSet
  refine w.integrableOn.congr_fun ?_ exterior_m
  intro x hx
  by_cases e : f x = 0
  · simp [indicator,e]
  exact indicator_of_mem (show x ∈ K from
    ⟨subset_closure (show x ∈ Function.support f from e),hx.out.le⟩) f

lemma cutoff_limit (c : ∀ x ≠ 0, ContinuousAt f x) (b : HasCompactSupport f) :
    Tendsto (fun n => ∫ x, shellCut n x • f x) atTop (𝓝 (∫ x in outsideBall, f x)) := by
  rw [← integral_indicator exterior_m]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖outsideBall.indicator f x‖)
    (fun n => (cutoff_int c b n).1) ((outside_int c b).integrable_indicator exterior_m).norm
    (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · by_cases e : x ∈ outsideBall
    · rw [indicator_of_mem e,norm_smul,shellCut,Real.norm_of_nonneg (cutoff_bounds n (norm_nonneg x)).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_bounds n (norm_nonneg _)).2
    · rw [shellCut,cutoff_zero n (show ‖x‖ ≤ 1 from le_of_not_gt e),zero_smul,norm_zero]
      exact norm_nonneg _
  · by_cases e : x ∈ outsideBall
    · rw [indicator_of_mem e]
      simpa only [one_smul] using (shellCut_limit (x:=x) e).smul
        (tendsto_const_nhds (x:=f x))
    · simp only [indicator_of_notMem e,shellCut,cutoff_zero _ (show ‖x‖ ≤ 1 from le_of_not_gt e),zero_smul]
      exact tendsto_const_nhds

lemma exterior_weak (c : ∀ x ≠ 0, DifferentiableAt ℝ f x)
    (d : ∀ x ≠ 0, ContinuousAt (fderiv ℝ f) x)
    (b : HasCompactSupport f) (u : R3) (n : ℕ) :
    (∫ x, shellCut n x • fderiv ℝ f x u) =
      -(∫ x, fderiv ℝ (shellCut n) x u • f x) := by
  have cf := fun x hx => (c x hx).continuousAt
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (cutoff_d_int cf b n u)
    (cutoff_int (fun x hx => (d x hx).clm_apply continuousAt_const) (der_supp b u) n)
    (cutoff_int cf b n) (fun x _ => (shellCut_deriv _ x).differentiableAt)
    (fun x h => c x (norm_pos_iff.mp (zero_lt_one.trans_le (shellCut_supp _ h))))

end
end CoulombR3.Section4.InitialWindow
