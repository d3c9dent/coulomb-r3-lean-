import CoulombR3.Section4.InitialWindowShell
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


def shellCut (n : ℕ) (x : R3) := cutoff n ‖x‖

lemma radius_deriv {x : R3} (h : x ≠ 0) :
    HasFDerivAt (fun y : R3 => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have e := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))
  simp only [Real.sqrt_sq (norm_nonneg _),two_smul,smul_add,← add_smul] at e
  rwa [show 1/(2*‖x‖) + 1/(2*‖x‖) = ‖x‖⁻¹ by ring] at e

lemma shellCut_deriv (n : ℕ) (x : R3) :
    HasFDerivAt (shellCut n) (shell n ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x)) x := by
  by_cases h : x = 0
  · subst x
    have v : (fun _ : R3 => (0:ℝ)) =ᶠ[𝓝 0] shellCut n := by
      filter_upwards [Metric.ball_mem_nhds (0:R3) zero_lt_one] with y hy
      exact (cutoff_zero n (mem_ball_zero_iff.mp hy).le).symm
    rw [norm_zero,inv_zero,zero_smul,smul_zero]
    exact (hasFDerivAt_const (0:ℝ) (0:R3)).congr_of_eventuallyEq v.symm
  exact (cutoff_deriv n _).comp_hasFDerivAt x (radius_deriv h)

lemma shellCut_c (n : ℕ) : Continuous (shellCut n) :=
  continuous_iff_continuousAt.mpr fun x => (shellCut_deriv n x).continuousAt

lemma shellCut_d (n : ℕ) (x u : R3) :
    fderiv ℝ (shellCut n) x u = shell n ‖x‖ * (‖x‖⁻¹ * ⟪x,u⟫) := by
  rw [(shellCut_deriv n x).fderiv]
  rfl

lemma shellCut_supp (n : ℕ) :
    tsupport (shellCut n) ⊆ {x | 1 ≤ ‖x‖} := by
  refine closure_minimal ?_ (isClosed_le continuous_const continuous_norm)
  intro x hx
  exact le_of_not_gt (fun h => hx (cutoff_zero n h.le))

lemma shellCut_limit {x : R3} (h : 1 < ‖x‖) :
    Tendsto (fun n => shellCut n x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [thin.eventually (gt_mem_nhds (sub_pos.mpr h))] with n hn
  exact (cutoff_one (r:=‖x‖) (n:=n) (by linarith)).symm

end
end CoulombR3.Section4.InitialWindow
