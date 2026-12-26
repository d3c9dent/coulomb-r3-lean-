import CoulombR3.Section4.InitialWindowMotion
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


open Picard.Box
local instance : ContinuousSMul ℝ E6 := csm E6

lemma pullback_growth (P : ClassicalDensity T) (ht : t ∈ Icc 0 T)
    (h : ∀ s ∈ Icc 0 t, P.D₀ s ≤ H) (z w : PhasePoint) :
    ‖lift ((trajectories P ht).atPhase z 0 - (trajectories P ht).atPhase w 0)‖ ≤
      ‖lift (z-w)‖ * Real.exp ((1+H)*t) := by
  let U := trajectories P ht
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  let b (r : ℝ) := ‖lift (U.atPhase z r - U.atPhase w r)‖
  have cb : ContinuousOn b (Icc 0 t) :=
    (lift.continuous.comp_continuousOn
      (((U.continuousOn z).sub (U.continuousOn w)).mono sub)).norm
  have hh := reverse_bound ht.1 (norm_nonneg (lift (z-w)))
    (w:=fun _ => 1+H) intervalIntegrable_const
    (fun r hr => add_nonneg zero_le_one ((gradient_nn P (sub hr)).trans (h r hr))) cb ?_
  · rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t] at hh
    exact hh
  intro s hs
  have ix := step_int P ht (sub hs) z
  have iy := step_int P ht (sub hs) w
  have i := ix.sub iy
  unfold b
  rw [U.equation z s (sub hs),U.equation w s (sub hs),add_sub_add_comm,
    ← intervalIntegral.integral_sub ix iy,map_add,← lift.intervalIntegral_comp_comm i]
  refine (norm_add_le ..).trans (add_le_add_right ?_ _)
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  rw [uIoc_of_ge hs.2,intervalIntegral.integral_of_le hs.2]
  have j := lift.integrable_comp i.def'
  rw [uIoc_of_ge hs.2] at j
  have u : Ioc s t ⊆ Icc 0 t := fun _ hr => ⟨hs.1.trans hr.1.le,hr.2⟩
  refine setIntegral_mono_on j.norm ((cb.integrableOn_Icc.mono_set u).const_mul (1+H))
    measurableSet_Ioc ?_
  intro r hr
  exact phase_lip P (sub (u hr)) (h r (u hr)) _ _

lemma slope_growth (P : ClassicalDensity T) (ht : t ∈ Icc 0 T)
    (hi : P.f 0 = I.p) (h : ∀ s ∈ Icc 0 t, P.D₀ s ≤ H) :
    Slope (P.f t) (grad I * Real.exp ((1+H)*t)) := by
  intro z w
  rw [from_initial P ht hi,from_initial P ht hi]
  exact (initial_slope I _ _).trans ((mul_le_mul_of_nonneg_left
    (pullback_growth P ht h z w) (grad_pos I).le).trans_eq (by ring))

end
end CoulombR3.Section4.InitialWindow
