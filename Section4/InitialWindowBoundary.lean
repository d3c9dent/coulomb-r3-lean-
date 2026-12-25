import CoulombR3.Section4.InitialWindowLayerLimit
import CoulombR3.Section4.InitialWindowDivergence
import CoulombR3.Section4.InitialWindowAngular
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

lemma directional (u : R3) (n : ℕ) (rp : 0 < r) (θ : Sphere₂) :
    fderiv ℝ (shellCut n) (r • (θ:R3)) u =
      shell n r * ⟪(θ:R3),u⟫ := by
  rw [shellCut_d,radial_norm θ rp.le,real_inner_smul_left,inv_mul_cancel_left₀ rp.ne']

lemma polar_boundary (c : ∀ x ≠ 0, ContinuousAt f x) (b : HasCompactSupport f)
    (u : R3) (n : ℕ) :
    (∫ x, fderiv ℝ (shellCut n) x u • f x) = ∫ r, shell n r • flux f u r := by
  rw [polar (cutoff_d_int c b n u)]
  refine Eq.trans (b:=∫ r in Ioi (0:ℝ), shell n r • flux f u r)
    (setIntegral_congr_fun measurableSet_Ioi ?_) ?_
  · intro r hr
    simp_rw [directional u n (show 0 < r from hr),mul_smul]
    rw [integral_smul,smul_comm]
    rfl
  · refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro r hr
    have z : shell n r = 0 := by_contra fun e => hr (zero_lt_one.trans (shell_range e).1)
    rw [z,zero_smul]

/-- Integration by parts on the exterior of the unit ball. The outward
normal of the exterior domain at its inner boundary is minus θ. -/
theorem exterior_parts (c : ∀ x ≠ 0, DifferentiableAt ℝ f x)
    (d : ∀ x ≠ 0, ContinuousAt (fderiv ℝ f) x)
    (b : HasCompactSupport f) (u : R3) :
    (∫ x in outsideBall, fderiv ℝ f x u) =
      -(∫ θ : Sphere₂, ⟪(θ:R3),u⟫ • f θ ∂surface) := by
  have cf := fun x hx => (c x hx).continuousAt
  have l := cutoff_limit
    (f:=fun x => fderiv ℝ f x u)
    (fun x hx => (d x hx).clm_apply continuousAt_const) (der_supp b u)
  have r := (shell_peak (flux_cont cf u)).neg
  have e : (∫ x in outsideBall, fderiv ℝ f x u) = -flux f u 1 := by
    refine tendsto_nhds_unique l (r.congr' (Eventually.of_forall fun n => ?_))
    exact ((exterior_weak c d b u n).trans (congrArg Neg.neg (polar_boundary cf b u n))).symm
  simpa only [flux,one_pow,one_smul,angular] using e

end
end CoulombR3.Section4.InitialWindow
