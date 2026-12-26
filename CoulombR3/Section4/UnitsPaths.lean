import CoulombR3.Section4.UnitsMarginal
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Units
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField MeanField.Evolution
open Quadratic Averages
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {Q : ClassicalDensity S}
  {F : Evolution T} {G : Evolution S} {ρ σ : Measure PhasePoint} {x₀ y₀ : R3}
  {α β γ θ : ℝ} {g : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}


lemma char_meas (F : Evolution T) : Measurable F.characteristic := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  exact (F.joint.comp (continuous_const (y:=(t:ℝ)) |>.prodMk continuous_id)).measurable

theorem independent_law [IsProbabilityMeasure (F.law 0)] (kn : k ≤ n) :
    MeasurePreserving (F.independent kn) (F.ensemble n) (copies F.pathLaw k) := by
  have j : IsProbabilityMeasure F.pathLaw :=
    (Measure.isProbabilityMeasure_map_iff (char_meas F).aemeasurable).mpr inferInstance
  have l : MeasurePreserving F.characteristic (F.law 0) F.pathLaw := ⟨char_meas F,rfl⟩
  exact (measurePreserving_pi (fun _ : Fin k => F.law 0) (fun _ => F.pathLaw)
    (f:=fun _ => F.characteristic) (fun _ => l)).comp
    (Marginal.select_preserve (F.law 0) (Fin.castLEEmb kn).injective)

lemma gap_m (F : Evolution T) (kn : k ≤ n) : Measurable (F.gap kn) := by
  have a : Measurable (F.independent kn) :=
    Measurable.of_eval fun i => (char_meas F).comp (measurable_pi_apply _)
  exact ((Marginal.paths_m _ kn).sub a).norm

lemma path_le (F : Evolution T) (kn : k ≤ n) (x : State n) (i : Fin k)
    (ht : t ∈ Icc 0 T) :
    ‖run x t (Fin.castLE kn i) - F.Φ t (x (Fin.castLE kn i))‖ ≤ F.gap kn x :=
  (ContinuousMap.norm_coe_le_norm ((Marginal.paths T kn x - F.independent kn x) i)
    ⟨t,ht⟩).trans (norm_le_pi_norm _ _)

lemma gap_up (F : Evolution T) (h : Clock b T S) (kn : k ≤ n) (x : State n) :
    (frame F h).gap kn (array b n x) ≤ stretch b * F.gap kn x := by
  have p : 0 ≤ stretch b * F.gap kn x := mul_nonneg (stretch_pos h.pos).le (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg p).mpr fun i => (ContinuousMap.norm_le _ p).mpr ?_
  intro t
  let j := Fin.castLE kn i
  change ‖run (array b n x) t j - (frame F h).Φ t (array b n x j)‖ ≤ _
  rw [runs h.pos _ t.property.1,entry,entry,frame_curve,← map_sub]
  exact (phase_norm h.pos _).trans (mul_le_mul_of_nonneg_left
    (path_le F kn x i (h.mem t.property)) (stretch_pos h.pos).le)

theorem fixed (v : F.Valid P) (h : Clock b T S) (w : F.Fixed k) :
    (frame F h).Fixed k := by
  have u := law_prob v (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,h.start.le⟩)
  have m := initial_law v h
  have z : IsProbabilityMeasure ((frame F h).law 0) := by
    rw [← m.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff m.measurable.aemeasurable).mpr u
  have sp := stretch_pos h.pos
  refine ⟨fun kn => independent_law kn,?_,?_⟩
  · intro δ dp ε ep
    filter_upwards [w.paths _ (div_pos dp sp) _ ep] with n e kn
    have a : MeasurableSet {x | δ ≤ (frame F h).gap kn x} :=
      measurableSet_le measurable_const (gap_m _ _)
    rw [← (array_law v h n).measureReal_preimage a.nullMeasurableSet]
    refine (measureReal_mono ?_).trans_lt (e kn)
    intro x hx
    exact (div_le_iff₀' sp).mpr ((show δ ≤ (frame F h).gap kn (array b n x) from hx).trans
      (gap_up _ h kn x))
  · intro δ dp
    filter_upwards [w.joint _ (div_pos dp sp),eventually_gt_atTop (0:ℕ)] with n e np kn t ht
    exact (joint_up v h (by exact_mod_cast np) kn ht).trans_lt
      ((lt_div_iff₀' sp).mp (e kn _ (h.mem ht)))

end
end CoulombR3.Section4.Units
