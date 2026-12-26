import CoulombR3.Section4.QuadraticMetric
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Quadratic
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 80000
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    {f : X → Y → ℝ} {ρ : Measure PhasePoint}


def confined (ρ : Measure PhasePoint) (R : ℝ) := ∀ᵐ z ∂ρ, ‖z‖ ≤ R

lemma supports (ht : t ∈ Icc 0 B.T) : confined (phaseDensity (B.f t)) B.C0 := by
  filter_upwards [phaseDensity_support_ae B.toVlasovBackground ht] with z hz
  exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])

lemma empirical_ae (x : State n) : ∀ᵐ z ∂empirical x, z ∈ range x :=
  (ae_map_iff (measurable_of_finite x).aemeasurable
    (finite_range x).measurableSet).mpr (Eventually.of_forall fun i => mem_range_self i)

lemma empirical_ball (x : State n) : confined (empirical x) ‖x‖ := by
  filter_upwards [empirical_ae x] with z hz
  obtain ⟨i,rfl⟩ := hz
  exact norm_le_pi_norm x i

instance [NeZero n] (x : State n) : IsProbabilityMeasure (empirical x) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite x).aemeasurable).mpr inferInstance

lemma sq_ball (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ S) : sq z w ≤ 2*(R+S)^2 :=
  (sq_upper z w).trans (by gcongr; exact (norm_sub_le _ _).trans (add_le_add hz hw))

lemma plan_finite {u : X → PhasePoint} {v : Y → PhasePoint}
    [IsProbabilityMeasure μ] (h : Plan μ ν π) (m : Measurable u) (l : Measurable v)
    (a : ∀ᵐ x ∂μ, ‖u x‖ ≤ R) (b : ∀ᵐ y ∂ν, ‖v y‖ ≤ S) :
    Integrable (fun p : X × Y => sq (u p.1) (v p.2)) π := by
  have := h.prob
  refine (integrable_const (2*(R+S)^2)).mono'
    (sq_meas.comp (m.prodMap l)).aestronglyMeasurable ?_
  filter_upwards [h.lift_left a,h.lift_right b] with p hp hq
  rw [Real.norm_of_nonneg (sq_nn ..)]
  exact sq_ball hp hq

variable {q : Measure (Fin n × PhasePoint)} [NeZero n]

lemma assign_finite (x : State n) (h : Plan (uniform n) ρ q) (b : confined ρ R) :
    Integrable (fun p => sq (x p.1) p.2) q :=
  plan_finite (R:=‖x‖) (S:=R) (v:=id) h (measurable_of_finite x) measurable_id
    (Eventually.of_forall (norm_le_pi_norm x)) b

lemma assign_has (x : State n) [IsProbabilityMeasure ρ] (b : confined ρ R) :
    (costs (fun i => sq (x i)) (uniform n) ρ).Nonempty :=
  ⟨_,_,selfPlan _ _,assign_finite x (selfPlan _ _) b,rfl⟩

lemma w2_has (x : State n) [IsProbabilityMeasure ρ] (b : confined ρ R) :
    (costs sq (empirical x) ρ).Nonempty :=
  ⟨_,_,selfPlan _ _,plan_finite (R:=‖x‖) (S:=R) (u:=id) (v:=id) (selfPlan (empirical x) ρ) measurable_id measurable_id (empirical_ball x) b,rfl⟩

end
end CoulombR3.Section4.Quadratic
