import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! Measurable envelopes of a countably branching scheme. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology
namespace CoulombR12.Projection
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open PiNat TopologicalSpace PolishSpace
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Y}
    {f : (ℕ → ℕ) → Y}

/-- Any measurable cover contains the measurable envelope almost everywhere. -/
lemma least [IsFiniteMeasure μ] {s t : Set Y} (h : s ⊆ t) (m : MeasurableSet t) :
    ∀ᵐ y ∂μ, y ∈ toMeasurable μ s → y ∈ t := by
  let u := toMeasurable μ s
  have l : μ u ≤ μ (u ∩ t) := by
    rw [show μ u = μ s from measure_toMeasurable s]
    exact measure_mono (subset_inter (subset_toMeasurable μ s) h)
  have eq : μ (u \ (u ∩ t)) = 0 := by
    rw [measure_sdiff inter_subset_left
      ((measurableSet_toMeasurable μ s).inter m).nullMeasurableSet (measure_ne_top _ _),
      tsub_eq_zero_of_le l]
  apply ae_iff.mpr
  refine measure_mono_null (fun y h => ?_) eq
  exact ⟨(not_imp.mp h).1,fun g => (not_imp.mp h).2 g.2⟩

variable [TopologicalSpace Y] [OpensMeasurableSpace Y]

def node (μ : Measure Y) (f : (ℕ → ℕ) → Y) (x : ℕ → ℕ) (n : ℕ) :=
  toMeasurable μ (f '' cylinder x n)

def Step (μ : Measure Y) (f : (ℕ → ℕ) → Y) (y : Y) (n : ℕ) (x : ℕ → ℕ) :=
  y ∈ node μ f x n → y ∈ closure (f '' cylinder x n) ∧
    ∃ x' ∈ cylinder x n, y ∈ node μ f x' (n+1)

lemma step [IsFiniteMeasure μ] (n : ℕ) (x : ℕ → ℕ) :
    ∀ᵐ y ∂μ, Step μ f y n x := by
  let U := ⋃ i : ℕ, node μ f (update x n i) (n+1)
  have m : MeasurableSet U := MeasurableSet.iUnion fun _ => measurableSet_toMeasurable _ _
  have sub : f '' cylinder x n ⊆ U := by
    rw [←iUnion_cylinder_update x n,image_iUnion]
    exact iUnion_mono fun i => subset_toMeasurable μ _
  filter_upwards [least sub m, least (μ:=μ) (s:=f '' cylinder x n)
    subset_closure isClosed_closure.measurableSet] with y hy h h₁
  obtain ⟨i,u⟩ := mem_iUnion.mp (hy h₁)
  exact ⟨h h₁,_,update_mem_cylinder x n i,u⟩

/-- Simultaneous countability comes from the finite prefixes, even though
the indexing functions themselves form an uncountable set. -/
lemma steps [IsFiniteMeasure μ] :
    ∀ᵐ y ∂μ, ∀ n x, Step μ f y n x := by
  refine ae_all_iff.mpr fun n => ?_
  let rep (u : Fin n → ℕ) (k : ℕ) := if h : k < n then u ⟨k,h⟩ else 0
  have h : ∀ᵐ y ∂μ, ∀ u : Fin n → ℕ, Step μ f y n (rep u) :=
    ae_all_iff.mpr fun u => step n _
  filter_upwards [h] with y hy x
  let u : Fin n → ℕ := fun k => x k
  have e : cylinder x n = cylinder (rep u) n := by
    apply mem_cylinder_iff_eq.mp
    intro i hi
    simp [rep,u,hi]
  unfold Step node
  rw [e]
  exact hy u

end
end CoulombR12.Projection
