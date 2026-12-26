import CoulombR3.Section4.InitialWindowCutoff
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


variable {f : R3 → R3} {m₀ : R3 → ℝ}

def outsideBall := {x : R3 | 1 < ‖x‖}
lemma exterior_m : MeasurableSet outsideBall :=
  measurableSet_lt measurable_const measurable_norm

lemma weighted_int (c : ∀ x ≠ 0, ContinuousAt f x) (b : HasCompactSupport f)
    (v : ∀ x ≠ 0, ContinuousAt m₀ x) (z : ∀ x, ‖x‖ ≤ 1 → m₀ x = 0) :
    Integrable (fun x => m₀ x • f x) := by
  have h : Continuous (fun x => m₀ x • f x) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases e : x = 0
    · subst x
      refine (continuousAt_const (y:=(0:R3))).congr ?_
      filter_upwards [Metric.ball_mem_nhds (0:R3) zero_lt_one] with y hy
      rw [z _ (mem_ball_zero_iff.mp hy).le,zero_smul]
    exact (v _ e).smul (c _ e)
  exact h.integrable_of_hasCompactSupport (b.smul_left (f:=m₀))

lemma cutoff_int (c : ∀ x ≠ 0, ContinuousAt f x) (b : HasCompactSupport f) (n : ℕ) :
    Integrable (fun x => shellCut n x • f x) :=
  weighted_int c b (fun _ _ => (shellCut_c _).continuousAt) (fun _ => cutoff_zero _)

lemma cutoff_d_int (c : ∀ x ≠ 0, ContinuousAt f x) (b : HasCompactSupport f)
    (n : ℕ) (u : R3) :
    Integrable (fun x => fderiv ℝ (shellCut n) x u • f x) := by
  simp_rw [shellCut_d]
  refine weighted_int c b ?_ ?_
  · intro x hx
    exact ((shell_c n).comp continuous_norm).continuousAt.mul
      ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).mul
        (continuous_id.inner continuous_const).continuousAt)
  · intro x hx
    have e : shell n ‖x‖ = 0 := by_contra fun ne => (shell_range ne).1.not_ge hx
    rw [e,zero_mul]

lemma der_supp (b : HasCompactSupport f) (u : R3) :
    HasCompactSupport (fun x => fderiv ℝ f x u) := by
  refine (b.fderiv ℝ).mono ?_
  intro x hx h
  exact hx (by simp [show fderiv ℝ f x = 0 from h])

end
end CoulombR3.Section4.InitialWindow
