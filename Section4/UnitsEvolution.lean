import CoulombR3.Section4.UnitsClassical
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


def frame (F : Evolution T) (_h : Clock b T S) : Evolution S where
  f := scaled b F.f
  Φ t z := phase b (F.Φ (b^3*t) (phase b⁻¹ z))
  joint := by
    have e : Continuous (fun p : ℝ × PhasePoint => (b^3*p.1,phase b⁻¹ p.2)) := by fun_prop
    have j := (phase b).continuous.comp (F.joint.comp e)
    exact j

lemma frame_curve (F : Evolution T) (h : Clock b T S) (t : ℝ) (z : PhasePoint) :
    (frame F h).Φ t (phase b z) = phase b (F.Φ (b^3*t) z) := by
  change phase b (F.Φ (b^3*t) (phase b⁻¹ (phase b z))) = _
  rw [cancel h.pos]

lemma frame_law (v : F.Valid P) (h : Clock b T S) (ht : t ∈ Icc 0 S) :
    MeasurePreserving (phase b) (F.law (b^3*t)) ((frame F h).law t) := by
  refine law_at (f:=F.f) h.pos ?_
  rw [v.fit _ (h.mem ht)]
  exact (P.jet.slice (h.mem ht)).measurable

lemma initial_law (v : F.Valid P) (h : Clock b T S) :
    MeasurePreserving (phase b) (F.law 0) ((frame F h).law 0) := by
  have m := frame_law v h (show (0:ℝ) ∈ Icc 0 S from ⟨le_rfl,h.stop.le⟩)
  rwa [mul_zero] at m

lemma reverse_law (bp : 0 < b) (m : MeasurePreserving (phase b) ρ σ) :
    MeasurePreserving (phase b⁻¹) σ ρ := by
  have a := (phase b⁻¹).continuous.measurable
  refine ⟨a,?_⟩
  rw [← m.map_eq,Measure.map_map a m.measurable,
    show (⇑(phase b⁻¹) ∘ phase b) = id from funext (cancel bp),Measure.map_id]

lemma conjugate {f : PhasePoint → PhasePoint} (bp : 0 < b)
    (m : MeasurePreserving f volume volume) :
    MeasurePreserving (⇑(phase b) ∘ f ∘ phase b⁻¹) volume volume := by
  have a := (phase b⁻¹).continuous.measurable
  have d := (phase b).continuous.measurable
  refine ⟨d.comp (m.measurable.comp a),?_⟩
  rw [← Measure.map_map d (m.measurable.comp a),← Measure.map_map m.measurable a,
    volume_phase (inv_pos.mpr bp),Measure.map_smul _ m.measurable.aemeasurable,m.map_eq,
    Measure.map_smul _ d.aemeasurable,volume_phase bp,smul_smul,
    ← ENNReal.ofReal_mul (by positivity),inv_pow,inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one,one_smul]

lemma frame_transport (v : F.Valid P) (h : Clock b T S) (ht : t ∈ Icc 0 S) :
    MeasurePreserving ((frame F h).Φ t) ((frame F h).law 0) ((frame F h).law t) :=
  (frame_law v h ht).comp ((v.transport _ (h.mem ht)).comp
    (reverse_law h.pos (initial_law v h)))

lemma law_prob (v : F.Valid P) (ht : t ∈ Icc 0 T) : IsProbabilityMeasure (F.law t) := by
  have h := v.transport _ ht
  have a : IsProbabilityMeasure (F.law 0) := by
    rw [law,v.fit _ ⟨le_rfl,ht.1.trans ht.2⟩]
    exact P.prob
  rw [← h.map_eq]
  exact (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr a

end
end CoulombR3.Section4.Units
