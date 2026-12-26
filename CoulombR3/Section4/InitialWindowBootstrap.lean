import CoulombR3.Section4.InitialWindowImprovement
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


lemma gradient_right (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (h : Improved I P t) :
    ∀ᶠ s in 𝓝 t, s ∈ Icc 0 T → ∀ z, dn (P.phaseD s z) ≤ 2*grad I := by
  let K := closedBall (0:PhasePoint) P.c₀
  let g (p : ℝ × PhasePoint) := dn (P.phaseD p.1 p.2)
  have c : ContinuousOn g (Icc 0 T ×ˢ K) :=
    dn_cont.comp_continuousOn (P.phaseC.mono (prod_mono Subset.rfl (subset_univ _)))
  have u := (isCompact_Icc.prod (isCompact_closedBall 0 P.c₀)).uniformContinuousOn_of_continuous c
  obtain ⟨δ,dp,dv⟩ := Metric.uniformContinuousOn_iff.mp u _ (sub_pos.mpr (strict_grad I))
  filter_upwards [Metric.ball_mem_nhds t dp] with s ds hs z
  by_cases b : z ∈ K
  · have e := dv (s,z) ⟨hs,b⟩ (t,z) ⟨ht,b⟩ (by
      simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using (mem_ball.mp ds))
    rw [Real.dist_eq,abs_lt] at e
    unfold g at e
    dsimp only at e
    linarith [h.2 z]
  · have e : P.phaseD s z = 0 := by_contra fun ne =>
      b (mem_closedBall_zero_iff.mpr (P.jetD.supp s hs z ne))
    have := grad_pos I
    simpa [e,dn] using (show 0 ≤ 2*grad I by positivity)

/-- Close both bootstrap assumptions by continuous induction, including
the right endpoint. The constants in the improved estimates are strict. -/
theorem bootstrap (P : ClassicalDensity T) (tp : 0 ≤ T)
    (hi : P.f 0 = I.p) (tw : T ≤ T₀ I) : ∀ t ∈ Icc 0 T, Trial I P t := by
  suffices Icc 0 T ⊆ {t | Trial I P t} from fun _ ht => this ht
  refine (trial_closed I P).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    (trial_zero P tp hi) ?_
  intro t ht h
  have a : t ∈ Icc 0 T := Ico_subset_Icc_self ht
  have q := improvement P a hi (a.2.trans tw) (fun _ hr => h hr)
  have z : Icc 0 T ∈ 𝓝[>] t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds ht.2)] with s hs st
    exact ⟨ht.1.trans (le_of_lt hs),st⟩
  filter_upwards [z,(support_right P a q).filter_mono nhdsWithin_le_nhds,
    (gradient_right P a q).filter_mono nhdsWithin_le_nhds] with s hs f d
  exact ⟨f hs,d hs⟩

end
end CoulombR3.Section4.InitialWindow
