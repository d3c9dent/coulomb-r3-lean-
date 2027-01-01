import CoulombR12.Units.Classical

/-! Conjugation of the characteristic flow and the product law. -/

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section4
namespace CoulombR12.Units
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField MeanField.Evolution
open CoulombR3.Section4.Quadratic CoulombR3.Section4.Averages
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : Density T} {Q : Density S}
  {F : Evolution T} {G : Evolution S} {ρ σ : Measure PhasePoint} {x₀ y₀ : R3}
  {α β γ θ : ℝ} {g : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}
open CoulombR3.Section4.Units (Clock array conjugate density frame iid law_at phase reverse_law scaled time_change undo vector_scaled)

lemma frame_law (v : F.Valid12 P) (h : Clock b T S) (ht : t ∈ Icc 0 S) :
    MeasurePreserving (phase b) (F.law (b^3*t)) ((frame F h).law t) := by
  refine law_at (f:=F.f) h.pos ?_
  rw [v.fit _ (h.mem ht)]
  exact (P.jet.slice (h.mem ht)).measurable

lemma initial_law (v : F.Valid12 P) (h : Clock b T S) :
    MeasurePreserving (phase b) (F.law 0) ((frame F h).law 0) := by
  have m := frame_law v h (show (0:ℝ) ∈ Icc 0 S from ⟨le_rfl,h.stop.le⟩)
  rwa [mul_zero] at m

lemma frame_transport (v : F.Valid12 P) (h : Clock b T S) (ht : t ∈ Icc 0 S) :
    MeasurePreserving ((frame F h).Φ t) ((frame F h).law 0) ((frame F h).law t) :=
  (frame_law v h ht).comp ((v.transport _ (h.mem ht)).comp
    (reverse_law h.pos (initial_law v h)))

lemma law_prob (v : F.Valid12 P) (ht : t ∈ Icc 0 T) : IsProbabilityMeasure (F.law t) := by
  have h := v.transport _ ht
  have a : IsProbabilityMeasure (F.law 0) := by
    rw [law,v.fit _ ⟨le_rfl,ht.1.trans ht.2⟩]
    exact P.prob
  rw [← h.map_eq]
  exact (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr a
open Picard.Box


lemma along_int (_v : F.Valid12 P) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    IntervalIntegrable (fun r => vector P.f r (F.Φ r z)) volume 0 t := by
  have a : Continuous (fun r => F.Φ r z) :=
    F.joint.comp (continuous_id.prodMk continuous_const)
  have u := (Window.mild P).toBox.vi _ a.continuousOn
  exact (u.mono_set (uIcc_subset_Icc
    (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,ht.1.trans ht.2⟩) ht)).intervalIntegrable

lemma frame_ode (v : F.Valid12 P) (h : Clock b T S) (ht : t ∈ Icc 0 S) (z : PhasePoint) :
    (frame F h).Φ t z = z +
      ∫ r in (0:ℝ)..t, vector (scaled b P.f) r ((frame F h).Φ r z) := by
  let w := phase b⁻¹ z
  change phase b (F.Φ (b^3*t) w) = _
  have q : F.Φ (b^3*t) w = w +
      ∫ r in (0:ℝ)..b^3*t, vector P.f r (F.Φ r w) := v.ode _ (h.mem ht) w
  rw [q,map_add,time_change (along_int v (h.mem ht) w),show phase b w = z from undo h.pos z]
  congr 1
  exact intervalIntegral.integral_congr fun r _ => vector_scaled h.pos P.f r (F.Φ (b^3*r) w)

lemma frame_valid (v : F.Valid12 P) (h : Clock b T S) (eq : Q.f = scaled b P.f) :
    (frame F h).Valid12 Q := by
  refine ⟨?_,?_,?_,fun t ht => conjugate h.pos (v.volume _ (h.mem ht)),
    fun t ht => frame_transport v h ht⟩
  · intro t ht
    rw [eq]
    change CoulombR3.Section4.Units.density b (F.f (b^3*t)) = _
    rw [v.fit _ (h.mem ht)]
    rfl
  · intro z
    change phase b (F.Φ (b^3*0) (phase b⁻¹ z)) = z
    rw [mul_zero,v.start,undo h.pos]
  · intro t ht z
    rw [eq]
    exact frame_ode v h ht z

lemma array_law (v : F.Valid12 P) (h : Clock b T S) (n : ℕ) :
    MeasurePreserving (array b n) (F.ensemble n) ((frame F h).ensemble n) := by
  have a := initial_law v h
  have i := law_prob v (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,h.start.le⟩)
  have j : IsProbabilityMeasure ((frame F h).law 0) := by
    rw [← a.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff a.measurable.aemeasurable).mpr i
  exact iid n a

end
end CoulombR12.Units
