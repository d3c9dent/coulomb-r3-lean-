import CoulombR3.Section4.InitialWindowTransport
import CoulombR3.Section4.InitialWindowDerivative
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


structure Trial (I : Initial) (P : ClassicalDensity T) (t : ℝ) : Prop where
  support : ∀ z, P.f t z ≠ 0 → ‖z.2‖ ≤ speed I+1
  derivative : ∀ z, dn (P.phaseD t z) ≤ 2*grad I

lemma trial_int {f : R3 → ℝ} (supp : ∀ v, f v ≠ 0 → ‖v‖ ≤ speed I + 1)
    (b : ∀ v, ‖f v‖ ≤ C) : ‖∫ v, f v‖ ≤ C * vol I := by
  have p := speed_nn I
  have i := isCompact_closedBall (0:R3) (speed I+1)
  have h := norm_setIntegral_le_of_norm_le_const i.measure_lt_top
    (f:=f) (μ:=volume) (C:=C) (fun v _ => b v)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv =>
    by_contra fun ne => hv (mem_closedBall_zero_iff.mpr (supp v ne))),
    ball_measure (by positivity)] at h
  exact h

lemma rho_nn (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x : R3) :
    0 ≤ rho (P.f t) x := integral_nonneg fun _ => P.nonneg _ ht _

lemma rho_high (ht : t ∈ Icc 0 T) (h : P.f 0 = I.p) (v : Trial I P t) (x : R3) :
    ‖rho (P.f t) x‖ ≤ vol I * height I := by
  rw [mul_comm]
  refine trial_int (fun y => v.support (x,y)) (fun y => ?_)
  rw [Real.norm_of_nonneg (P.nonneg _ ht _)]
  exact uniform P ht h _

lemma rho_diff (ht : t ∈ Icc 0 T) (v : Trial I P t) (x y : R3) :
    ‖rho (P.f t) x - rho (P.f t) y‖ ≤ (2*vol I*grad I)*‖x-y‖ := by
  have e := slope_of_grad (P.phaseDeriv t ht) v.derivative
  rw [rho,rho,← integral_sub (velocity_int P ht x) (velocity_int P ht y)]
  refine (trial_int (I:=I) (fun u ne => ?_) (e.space x y)).trans_eq (by ring)
  by_cases a : P.f t (x,u) = 0
  · exact v.support (y,u) (fun he => ne (by simp [a,he]))
  exact v.support (x,u) a

lemma rho_grad (ht : t ∈ Icc 0 T) (v : Trial I P t) (x : R3) :
    ‖fderiv ℝ (rho (P.f t)) x‖ ≤ 2*vol I*grad I := by
  have := grad_pos I
  have := vol_pos I
  have h : LipschitzWith ⟨2*vol I*grad I,by positivity⟩ (rho (P.f t)) :=
    lipschitzWith_iff_norm_sub_le.mpr (rho_diff ht v)
  exact (((rho_c1 P ht).differentiable one_ne_zero x).hasFDerivAt).le_of_lipschitz h

end
end CoulombR3.Section4.InitialWindow
