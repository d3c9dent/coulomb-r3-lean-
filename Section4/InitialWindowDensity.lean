import CoulombR3.Section4.InitialWindowClassical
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


def rho (g : PhasePoint → ℝ) (x : R3) := ∫ v : R3, g (x,v)
def spatialD (P : ClassicalDensity T) (t : ℝ) (x v : R3) := (P.phaseD t (x,v)).comp incX
def slab (P : ClassicalDensity T) :=
  (closedBall (0:R3) P.c₀).indicator (fun _ => P.cf)

lemma slab_int (P : ClassicalDensity T) : Integrable (slab P) :=
  (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
    measurableSet_closedBall

lemma spatial_cont (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) :
    Continuous (uncurry (spatialD P t)) := by
  exact (P.jetD.slice ht).clm_comp continuous_const

lemma spatial_le (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x v : R3) :
    ‖spatialD P t x v‖ ≤ slab P v := by
  have b : ‖spatialD P t x v‖ ≤ ‖P.phaseD t (x,v)‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    have e : ‖incX u‖ = ‖u‖ := by
      change ‖(u,(0:R3))‖ = _
      simp [Prod.norm_def]
    exact (P.phaseD t (x,v)).le_opNorm (incX u) |>.trans_eq (by rw [e])
  refine b.trans ?_
  by_cases h : v ∈ closedBall (0:R3) P.c₀
  · rw [slab,indicator_of_mem h]
    exact P.derivBound _ ht _
  · have a : P.phaseD t (x,v) = 0 := by
      by_contra ne
      exact h (mem_closedBall_zero_iff.mpr ((norm_snd_le (x,v)).trans
        (P.jetD.supp _ ht _ ne)))
    rw [slab,indicator_of_notMem h,a,norm_zero]

lemma spatial_int (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x : R3) :
    Integrable (spatialD P t x) :=
  (slab_int P).mono'
    ((spatial_cont P ht).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall (spatial_le P ht x))

lemma velocity_int (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x : R3) :
    Integrable (fun v : R3 => P.f t (x,v)) := by
  refine ((P.jet.slice ht).comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 P.c₀) ?_
  intro v hv
  exact mem_closedBall_zero_iff.mpr ((norm_snd_le (x,v)).trans (P.jet.supp _ ht _ hv))

lemma rho_supp (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) {x : R3}
    (ne : rho (P.f t) x ≠ 0) : ‖x‖ ≤ P.c₀ := by
  by_contra! h
  have e (v : R3) : P.f t (x,v) = 0 :=
    by_contra fun q => h.not_ge ((norm_fst_le (x,v)).trans (P.jet.supp _ ht _ q))
  exact ne (by simp [rho,e])

end
end CoulombR3.Section4.InitialWindow
