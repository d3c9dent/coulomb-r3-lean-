import CoulombR3.Section4.InitialWindowBootstrap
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


def phaseRadius (I : Initial) := I.solution.c₀ + (speed I + 1)

lemma phase_cap (P : ClassicalDensity T) (tp : 0 ≤ T)
    (hi : P.f 0 = I.p) (tw : T ≤ T₀ I) :
    ∀ z, P.f T z ≠ 0 → ‖z‖ ≤ phaseRadius I := by
  intro z ne
  have ht : T ∈ Icc 0 T := ⟨tp,le_rfl⟩
  have o : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,tp⟩
  have b := bootstrap P tp hi tw
  let U := trajectories P ht
  have cb : ∀ r ∈ Icc 0 T, ‖(U.atPhase z r).2‖ ≤ speed I+1 :=
    fun r hr => (b r hr).support _ (by rw [along P ht z hr]; exact ne)
  have p : ‖(U.atPhase z 0).1‖ ≤ I.solution.c₀ := by
    have h : I.solution.f 0 (U.atPhase z 0) ≠ 0 := by
      rw [I.solution_initial,← hi,along P ht z o]
      exact ne
    exact (norm_fst_le _).trans (I.solution.jet.supp 0 ⟨le_rfl,I.positive.le⟩ _ h)
  have v := congrArg (ContinuousLinearMap.fst ℝ R3 R3) (U.equation z 0 o)
  rw [map_add,← ContinuousLinearMap.intervalIntegral_comp_comm _ (step_int P ht o z)] at v
  have j : ‖(U.atPhase z 0).1 - z.1‖ ≤ (speed I+1)*T := by
    rw [show (U.atPhase z 0).1 - z.1 = _ from sub_eq_iff_eq_add'.mpr v]
    have l : |0-T| = T := by rw [zero_sub,abs_neg,abs_of_nonneg tp]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (a:=T) (b:=0)
      (f:=fun r => (U.atPhase z r).2)
      (fun r hr => cb r (uIcc_subset_Icc ht o (uIoc_subset_uIcc hr)))).trans_eq (by rw [l])
  rw [norm_sub_rev] at j
  have e := (norm_le_norm_sub_add z.1 (U.atPhase z 0).1).trans (add_le_add j p)
  have sp := speed_nn I
  have up : T ≤ 1 := (tw.trans (half I)).trans (by norm_num)
  rw [Prod.norm_def,phaseRadius]
  exact max_le (e.trans (by nlinarith)) ((b _ ht).support z ne |>.trans
    (le_add_of_nonneg_left (zero_le_one.trans I.solution.hc₀)))

lemma accumulated (P : ClassicalDensity T) (tp : 0 ≤ T)
    (hi : P.f 0 = I.p) (tw : T ≤ T₀ I) :
    (∫ t in (0:ℝ)..T, P.D₀ t) ≤ slope I := by
  have h := bootstrap P tp hi tw
  rw [intervalIntegral.integral_of_le tp]
  have j : Ioc 0 T ⊆ Icc 0 T := Ioc_subset_Icc_self
  refine (setIntegral_mono_on ((gradient_integrable P tp).mono_set j)
    (integrableOn_const (C:=slope I) measure_Ioc_lt_top.ne) measurableSet_Ioc
    (fun r hr => slope_bound (j hr) hi (h _ (j hr)))).trans ?_
  rw [setIntegral_const,Real.volume_real_Ioc_of_le tp,sub_zero,smul_eq_mul]
  exact mul_le_of_le_one_left (slope_pos I).le ((tw.trans (half I)).trans (by norm_num))

end
end CoulombR3.Section4.InitialWindow
