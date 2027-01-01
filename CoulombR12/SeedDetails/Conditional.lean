import CoulombR12.Seeds.Integral

/-! The normalized product of all omitted clocks is a probability kernel jointly in the sample and the retained times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SeedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Reduction.Blocks Coordinates.Replay
open TreeVolume (Ed Times bridges lost label)
open FirstEquality (omitted chords mem_chords mapped_edges)
open Specification (insideCost omitted_if chord_image outer_count)
variable {n : ℕ} {H : Full n} {w : Coordinates.Range} {a₀ : Specification.Route w H}

open FirstEquality (Rest)
open Specification (omittedIntegral probabilities stitch probability normalized)
variable {X : Type} [MeasurableSpace X] {q : Coordinates.Range.Branch H}
  {μ : X → Sym2 (Fin n) → Measure ℝ} [∀ x j, IsFiniteMeasure (μ x j)]
  (p : ∀ x j, μ x j univ ≠ 0)
  (h : ∀ j ∈ H.edgeSet, Draws.Family (fun x => μ x j))

lemma normalized_family {ν : X → Measure ℝ} (m : Draws.Family ν) :
    Draws.Family (fun x => probability (ν x)) := by
  intro R mr
  simp only [probability,smul_apply,smul_eq_mul]
  exact (m _ MeasurableSet.univ).inv.mul (m R mr)

omit [MeasurableSpace X] in
include p in
lemma omitted_prob (q : Coordinates.Range.Branch H) (x : X) :
    IsProbabilityMeasure (probabilities q (μ x)) := by
  let ν (j : Rest (label q)) := Pins.along H (μ x) j.val
  have f : ∀ j, IsFiniteMeasure (ν j) := fun _ => by unfold ν;infer_instance
  have u : ∀ j, IsProbabilityMeasure (probability (ν j)) := by
    intro j
    apply normalized
    by_cases z : j.val ∈ H.edgeSet
    · simpa only [ν,Pins.along,z,↓reduceIte] using p x j.val
    simp [ν,Pins.along,z]
  change IsProbabilityMeasure (Measure.pi (fun j => probability (ν j)))
  infer_instance

include p h in
lemma omitted_family (q : Coordinates.Range.Branch H) :
    Draws.Family (fun x => probabilities q (μ x)) := by
  let ν (x : X) (j : Rest (label q)) := Pins.along H (μ x) j.val
  have f : ∀ x j, IsFiniteMeasure (ν x j) := fun _ _ => by unfold ν;infer_instance
  have u : ∀ x j, IsProbabilityMeasure (probability (ν x j)) := by
    intro x j
    apply normalized
    by_cases z : j.val ∈ H.edgeSet
    · simpa only [ν,Pins.along,z,↓reduceIte] using p x j.val
    simp [ν,Pins.along,z]
  refine Draws.product (μ:=fun x j => probability (ν x j)) fun j => normalized_family ?_
  by_cases z : j.val ∈ H.edgeSet
  · simpa only [ν,Pins.along,z,↓reduceIte] using h j.val z
  simp only [ν,Pins.along,z,↓reduceIte]
  exact fun _ _ => measurable_const

include p h in
theorem conditional_measurable (q : Coordinates.Range.Branch H) {K : Set (X × Pins.Times n)}
    (m : MeasurableSet K) :
    Measurable fun y : X × Times q => omittedIntegral q (μ y.1) (Prod.mk y.1 ⁻¹' K) y.2 := by
  let ν (y : X × Times q) := probabilities q (μ y.1)
  have u : ∀ y, IsProbabilityMeasure (ν y) := fun y => omitted_prob p q y.1
  have v : Draws.Family ν := fun _ l => (omitted_family p h q _ l).comp measurable_fst
  let f : (X × Times q) × (Rest (label q) → ℝ) → X × Pins.Times n :=
    fun y => (y.1.1,stitch q (y.1.2,y.2))
  have a : Measurable f := measurable_fst.fst.prodMk
    ((Specification.stitch_meas q).comp (measurable_fst.snd.prodMk measurable_snd))
  exact Draws.section_measure v (m.preimage a)

end
end CoulombR12.SeedDetails
