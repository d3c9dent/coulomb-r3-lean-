import CoulombR3.Section4.InitialWindowPolar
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


lemma shell_test {h : ℝ → R3} (c : ContinuousOn h (Ioi 0)) (n : ℕ) :
    Integrable (fun r => shell n r • h r) := by
  have ct : Continuous (fun r => shell n r • h r) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    by_cases hp : 0 < r
    · exact (shell_c n).continuousAt.smul (c.continuousAt (Ioi_mem_nhds hp))
    refine (continuousAt_const (y:=(0:R3))).congr ?_
    filter_upwards [gt_mem_nhds (lt_of_le_of_lt (not_lt.mp hp) zero_lt_one)] with t ht
    have e : shell n t = 0 := by_contra fun ne => (shell_range ne).1.not_ge ht.le
    simp [e]
  apply ct.integrable_of_hasCompactSupport
  exact ((layer n).hasCompactSupport_normed (μ:=volume)).smul_right

lemma shell_peak {h : ℝ → R3} (c : ContinuousOn h (Ioi 0)) :
    Tendsto (fun n => ∫ r, shell n r • h r) atTop (𝓝 (h 1)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε ep
  have a : ContinuousAt h 1 := c.continuousAt (Ioi_mem_nhds zero_lt_one)
  obtain ⟨δ,dp,hδ⟩ := Metric.continuousAt_iff.mp a (ε/2) (half_pos ep)
  filter_upwards [thin.eventually (gt_mem_nhds dp)] with n hn
  have e : (∫ r, shell n r • h 1) = h 1 := (layer n).integral_normed_smul volume _
  rw [dist_eq_norm,← e,← integral_sub (shell_test c n) ((shell_int n).smul_const _)]
  refine (norm_integral_le_of_norm_le ((shell_int n).mul_const (ε/2))
    (Eventually.of_forall fun r => ?_)).trans_lt ?_
  · rw [← smul_sub,norm_smul,Real.norm_of_nonneg (shell_nn n _)]
    by_cases ne : shell n r = 0
    · simp [ne]
    apply mul_le_mul_of_nonneg_left _ (shell_nn n _)
    rw [← dist_eq_norm]
    refine le_of_lt (hδ ?_)
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr (shell_range ne).1)]
    linarith [(shell_range ne).2]
  · rw [integral_mul_const,shell_mass,one_mul]
    exact half_lt_self ep

end
end CoulombR3.Section4.InitialWindow
