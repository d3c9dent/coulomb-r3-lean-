import CoulombR3.Section4.MeanFieldJoined
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.MeanField
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Averages Background TreeVolume
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {P : ClassicalDensity T} {G : Background.Solution a T}
    {ρ σ : Measure PhasePoint} {A M H : ℝ} {I : Picard.Initial}


lemma gradient_integrable (P : ClassicalDensity T) (ht : 0 ≤ T) :
    IntegrableOn P.D₀ (Icc 0 T) :=
  (sup_integrable ht P.cj P.bj).congr_fun
    (fun t h => (P.d_eq t h).symm) measurableSet_Icc

lemma weighted (P : ClassicalDensity T) (ht : 0 ≤ T) (a : ℝ) :
    IntegrableOn (fun t => (t+a)*P.D₀ t) (Icc 0 T) :=
  (gradient_integrable P ht).continuousOn_mul (continuousOn_id.add continuousOn_const)
    isCompact_Icc

lemma gradient_nn (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) : 0 ≤ P.D₀ t :=
  (norm_nonneg _).trans (P.bd t ht 0)

/-- Restriction in time can only decrease the field budget. -/
lemma shorten_budget (P : ClassicalDensity T)
    (hs : 0 ≤ S) (st : S ≤ T) (ha : 0 ≤ a) (ab : a ≤ b) :
    (∫ t in Icc 0 S, (t+a)*(P.shorten st).D₀ t) ≤ ∫ t in Icc 0 T, (t+b)*P.D₀ t := by
  have j := weighted P (hs.trans st) b
  have i : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right st
  apply (setIntegral_mono_on (weighted (P.shorten st) hs a)
    (j.mono_set i) measurableSet_Icc ?_).trans
  · refine setIntegral_mono_set j ?_ i.eventuallySubset
    exact (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t h =>
      mul_nonneg (add_nonneg h.1 (ha.trans ab)) (gradient_nn P h))
  · exact fun t h => mul_le_mul_of_nonneg_right (add_le_add_right ab _) (gradient_nn P (i h))

theorem eventually_budget (P : ClassicalDensity T) (ht : 0 < T)
    (admissible : (∫ t in Icc 0 T, t*P.D₀ t) < 1/16) :
    ∃ a : ℝ, 0 < a ∧ a ≤ T ∧ (∫ t in Icc 0 T, (t+a)*P.D₀ t) ≤ 1/16 := by
  have g := gradient_integrable P ht.le
  have h : IntegrableOn (fun t => t*P.D₀ t) (Icc 0 T) :=
    g.continuousOn_mul continuousOn_id isCompact_Icc
  have c : Continuous (fun a : ℝ => (∫ t in Icc 0 T, t*P.D₀ t) +
      a*(∫ t in Icc 0 T, P.D₀ t)) := by fun_prop
  have e := c.continuousWithinAt (x:=0) (s:=Ioi (0:ℝ)) |>.tendsto
  have r : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), (∫ t in Icc 0 T, t*P.D₀ t) +
      a*(∫ t in Icc 0 T, P.D₀ t) < 1/16 := e.eventually (gt_mem_nhds (by simpa using admissible))
  have ra : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  have rb : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), a ≤ T := mem_nhdsWithin_of_mem_nhds (ge_mem_nhds ht)
  obtain ⟨a,ha,at₀,f⟩ := (ra.and (rb.and r)).exists
  refine ⟨a,ha,at₀,?_⟩
  simp_rw [add_mul]
  rw [integral_add h (g.const_mul _),integral_const_mul]
  exact le_of_lt f

end
end CoulombR3.Section4.MeanField
