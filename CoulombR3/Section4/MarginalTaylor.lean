import CoulombR3.Section4.MarginalDensity
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Marginal
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Averages Energy TreeVolume
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ σ : Measure PhasePoint} {G : Background.Solution a T} {P : Background.ClassicalDensity T}
    {i j₀ : Fin n} {E F : Set (State n)} {A : Set (State k)} {α β γ θ : ℝ}

variable (P : Background.ClassicalDensity T) (ht : t ∈ Icc 0 T)
include ht

lemma d_lip (z w : PhasePoint) :
    ‖P.phaseD t z - P.phaseD t w‖ ≤ P.cf * ‖z-w‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ => (P.phaseDeriv2 t ht y).hasFDerivWithinAt)
    (fun y _ => P.derivBound2 t ht y) convex_univ (mem_univ w) (mem_univ z)

lemma taylor_along (z h : PhasePoint) (s : ℝ) (hs : 0 ≤ s) :
    P.phaseD t (z + s • h) h ≤ P.phaseD t z h + P.cf*‖h‖^2*s := by
  have u := d_lip P ht (z+s•h) z
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs] at u
  have b := ((P.phaseD t (z+s•h)-P.phaseD t z).le_opNorm h).trans
    (mul_le_mul_of_nonneg_right u (norm_nonneg h))
  change ‖P.phaseD t (z+s•h) h - P.phaseD t z h‖ ≤ _ at b
  rw [Real.norm_eq_abs] at b
  linarith [(abs_le.mp b).2]

lemma taylor (z h : PhasePoint) :
    P.f t (z+h) ≤ P.f t z + P.phaseD t z h + (P.cf/2)*‖h‖^2 := by
  let l (s : ℝ) := z+s•h
  let g (s : ℝ) := P.phaseD t (l s) h
  have d (s : ℝ) : HasDerivAt (P.f t ∘ l) (g s) s := by
    have a : HasDerivAt l h s := by
      simpa only [one_smul,l] using ((hasDerivAt_id' s).smul_const h).const_add z
    exact (P.phaseDeriv t ht (l s)).comp_hasDerivAt s a
  have c : Continuous g := by
    have m : Continuous (P.phaseD t) := continuous_iff_continuousAt.mpr
      fun y => (P.phaseDeriv2 t ht y).continuousAt
    have r : Continuous l := by unfold l; fun_prop
    exact (m.comp r).clm_apply continuous_const
  have i := c.intervalIntegrable (μ:=volume) 0 1
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s) i
  have u : IntervalIntegrable (fun s : ℝ => P.cf*‖h‖^2*s) volume 0 1 :=
    (continuous_const.mul continuous_id').intervalIntegrable _ _
  have b := intervalIntegral.integral_mono_on zero_le_one i
    ((intervalIntegrable_const (c:=P.phaseD t z h)).add u)
    (fun s hs => taylor_along P ht z h s hs.1)
  rw [e,intervalIntegral.integral_add intervalIntegrable_const u,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,integral_id] at b
  simp only [comp_apply,l,one_smul,zero_smul,add_zero,sub_zero,smul_eq_mul] at b
  linarith

end
end CoulombR3.Section4.Marginal
