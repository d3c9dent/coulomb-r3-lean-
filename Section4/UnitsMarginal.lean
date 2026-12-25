import CoulombR3.Section4.UnitsEnergy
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


lemma first_scaled (b : ℝ) (kn : k ≤ n) (x : State n) :
    Marginal.first kn (array b n x) = array b k (Marginal.first kn x) := rfl

lemma particle_law (v : F.Valid P) (h : Clock b T S) (np : 0 < (n:ℝ))
    (ht : t ∈ Icc 0 S) :
    MeasurePreserving (array b n) (Marginal.evolve (F.ensemble n) (b^3*t))
      (Marginal.evolve ((frame F h).ensemble n) t) := by
  have m := (array b n).continuous.measurable
  refine ⟨m,?_⟩
  rw [Marginal.evolve,Marginal.evolve,← (array_law v h n).map_eq,
    Measure.map_map m (run_meas np (h.mem ht).1),Measure.map_map (run_meas np ht.1) m]
  exact congrArg (fun f => (F.ensemble n).map f) (funext fun x => (runs h.pos x ht.1).symm)

lemma joint_law (v : F.Valid P) (h : Clock b T S) (np : 0 < (n:ℝ))
    (kn : k ≤ n) (ht : t ∈ Icc 0 S) :
    MeasurePreserving (array b k) (Marginal.trueLaw (F.law 0) kn (b^3*t))
      (Marginal.trueLaw ((frame F h).law 0) kn t) := by
  have p := particle_law v h np ht
  have m := (array b k).continuous.measurable
  refine ⟨m,?_⟩
  change Measure.map (array b k) (Measure.map (Marginal.first kn)
      (Marginal.evolve (F.ensemble n) (b^3*t))) =
    Measure.map (Marginal.first kn) (Marginal.evolve ((frame F h).ensemble n) t)
  rw [← p.map_eq,Measure.map_map m (Marginal.first_m kn),
    Measure.map_map (Marginal.first_m kn) p.measurable]
  rfl

lemma iid_law (v : F.Valid P) (h : Clock b T S) (k : ℕ) (ht : t ∈ Icc 0 S) :
    MeasurePreserving (array b k) (copies (F.law (b^3*t)) k) (copies ((frame F h).law t) k) := by
  have m := frame_law v h ht
  have p := law_prob v (h.mem ht)
  have q : IsProbabilityMeasure ((frame F h).law t) := by
    rw [← m.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff m.measurable.aemeasurable).mpr p
  exact iid k m

lemma joint_up (v : F.Valid P) (h : Clock b T S) (np : 0 < (n:ℝ))
    (kn : k ≤ n) (ht : t ∈ Icc 0 S) :
    (frame F h).jointDist kn t ≤ stretch b * F.jointDist kn (b^3*t) := by
  unfold jointDist
  rw [← (joint_law v h np kn ht).map_eq,← (iid_law v h k ht).map_eq]
  exact jw_image h.pos _ _

lemma tv_exact (bp : 0 < b) (μ ν : Measure (State k))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Marginal.tv (μ.map (array b k)) (ν.map (array b k)) = Marginal.tv μ ν := by
  have m := (array b k).continuous.measurable
  have := (Measure.isProbabilityMeasure_map_iff (μ:=μ) m.aemeasurable).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ:=ν) m.aemeasurable).mpr inferInstance
  refine le_antisymm (Marginal.map_tv m) ?_
  have r := (array b⁻¹ k).continuous.measurable
  have a := Marginal.map_tv (μ:=μ.map (array b k)) (ξ:=ν.map (array b k)) r
  rwa [Measure.map_map r m,Measure.map_map r m,
    show ⇑(array b⁻¹ k) ∘ array b k = id from funext (array_cancel bp),
    Measure.map_id,Measure.map_id] at a

lemma distance_eq (v : F.Valid P) (h : Clock b T S) (np : 0 < (n:ℝ))
    (kn : k ≤ n) (ht : t ∈ Icc 0 S) :
    (frame F h).distance kn t = F.distance kn (b^3*t) := by
  have := law_prob v (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,h.start.le⟩)
  have := law_prob v (h.mem ht)
  have := Marginal.evolve_prob (M:=F.ensemble n) np (h.mem ht).1
  have p : IsProbabilityMeasure (Marginal.trueLaw (F.law 0) kn (b^3*t)) :=
    Marginal.marginal_prob kn
  unfold distance
  rw [← (joint_law v h np kn ht).map_eq,← (iid_law v h k ht).map_eq]
  exact tv_exact h.pos _ _

end
end CoulombR3.Section4.Units
