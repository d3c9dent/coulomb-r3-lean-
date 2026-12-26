import CoulombR3.Section4.MatchingGap
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Matching
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Type} [Fintype I] {A : X → I} {D' : Y → I}
    {q : Measure (X × Y)}


variable {J : ℕ → Type} [∀ i, Fintype (J i)] {F : X → Y → ℝ}

/-- Finer partitions agree on every coarser ancestor. The part at level
zero will be matched exactly when its left and right masses agree. -/
structure Grid (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    (J : ℕ → Type) [∀ i, Fintype (J i)] where
  left : ∀ i, X → J i
  right : ∀ i, Y → J i
  ml : ∀ i, Partition (left i)
  mr : ∀ i, Partition (right i)
  refines : ∀ {j i}, j ≤ i → ∀ x y, left i x = right i y → left j x = right j y
  price : ℕ → ℝ
  nn : ∀ i, 0 ≤ price i

namespace Grid
variable (G : Grid X Y J)
def bill (m : ℕ) (μ : Measure X) (ν : Measure Y) :=
  ∑ j ∈ Finset.range m, G.price j * gap (G.left (j+1)) (G.right (j+1)) μ ν

def Valid (F : X → Y → ℝ) (μ : Measure X) (ν : Measure Y) :=
  ∀ (i : ℕ) (q : Measure (X × Y)), q.map Prod.fst ≤ μ → q.map Prod.snd ≤ ν →
    (∀ᵐ z ∂q, G.left i z.1 = G.right i z.2) →
    ∀ᵐ z ∂q, F z.1 z.2 ≤ G.price i

theorem layer_cost [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (m : Measurable (uncurry F)) (nn : ∀ x y, 0 ≤ F x y)
    (a : G.Valid F μ ν) (i : ℕ) :
    let q := layer (G.left i) (G.right i) μ ν
    Integrable (uncurry F) q ∧ (∫ z, F z.1 z.2 ∂q) ≤ G.price i * μ.real univ := by
  intro q
  have h := layer_plan (G.left i) (G.right i) μ ν
  have l : q.map Prod.fst ≤ μ := h.left.le.trans (slice_le (G.ml i) _ _ _)
  have r : q.map Prod.snd ≤ ν := h.right.le.trans (slice_le (G.mr i) _ _ _)
  have v : q univ ≤ μ univ := by
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using l univ
  have : IsFiniteMeasure q := ⟨lt_of_le_of_lt v (measure_lt_top μ _)⟩
  have u := a i q l r (layer_same (G.ml i) (G.mr i) μ ν)
  have t : Integrable (uncurry F) q := by
    refine (integrable_const (G.price i)).mono' m.aestronglyMeasurable ?_
    filter_upwards [u] with z h'
    exact (Real.norm_of_nonneg (nn z.1 z.2)).le.trans h'
  refine ⟨t,(integral_mono_ae t (integrable_const _) u).trans ?_⟩
  rw [integral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) v) (G.nn i)

end Grid

end
end CoulombR3.Section4.Matching
