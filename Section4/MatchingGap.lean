import CoulombR3.Section4.MatchingLayer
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


variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def gap (A : X → I) (D : Y → I) (μ : Measure X) (ν : Measure Y) :=
  ∑ i, |μ.real (cell A i) - ν.real (cell D i)|

lemma accounting (a : Partition A) (D : Y → I) (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Y) (E : Set X) :
    (rest A D μ ν).real E + (slice A D μ ν).real E = μ.real E := by
  have := isFiniteMeasure_of_le μ (slice_le a D μ ν)
  rw [←measureReal_add_apply,reassemble a]

lemma balanced (a : Partition A) (b : Partition D') (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {E : Set X} {F : Set Y}
    (m : MeasurableSet E) (l : MeasurableSet F)
    (ok : ∀ x y, A x = D' y → (x ∈ E ↔ y ∈ F)) :
    (rest A D' μ ν).real E - (rest D' A ν μ).real F = μ.real E - ν.real F := by
  have h := layer_plan A D' μ ν
  have q : (slice A D' μ ν).real E = (slice D' A ν μ).real F := by
    rw [Measure.real_def,Measure.real_def,←h.left,←h.right,Measure.map_apply measurable_fst m,
      Measure.map_apply measurable_snd l]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [layer_same a b μ ν] with z hz
    exact ok _ _ hz
  linarith only [q,accounting a D' μ ν E,accounting b A ν μ F]

lemma gap_rest {J : Type} [Fintype J] {f : X → J} {g : Y → J}
    (a : Partition A) (b : Partition D') (m : Partition f) (l : Partition g)
    (ok : ∀ x y, A x = D' y → f x = g y) :
    gap f g (rest A D' μ ν) (rest D' A ν μ) = gap f g μ ν := by
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg abs (balanced a b μ ν (m j) (l j) fun x y h => by
    change f x = j ↔ g y = j
    rw [ok x y h])

lemma gap_symm (A : X → I) (D : Y → I) (μ : Measure X) (ν : Measure Y) :
    gap A D μ ν = gap D A ν μ := Finset.sum_congr rfl fun _ _ => abs_sub_comm .. 

lemma left_mass (a : Partition A) (b : Partition D') :
    (rest A D' μ ν).real univ ≤ gap A D' μ ν := by
  rw [←cell_sum a,←gap_rest a b a b (fun _ _ e => e)]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases le_total (μ (cell A i)) (ν (cell D' i)) with h|h
  · rw [full_cell a h]
    exact abs_nonneg _
  rw [full_cell b h,sub_zero]
  exact le_abs_self _

lemma root_plan (a : Partition A) (b : Partition D') (h : gap A D' μ ν = 0) :
    Plan μ ν (layer A D' μ ν) := by
  have eq {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
      {u : X → I} {v : Y → I} {α : Measure X} {β : Measure Y}
      [IsFiniteMeasure α] [IsFiniteMeasure β] (m : Partition u) (l : Partition v)
      (e : gap u v α β = 0) : slice u v α β = α := by
    have n := le_antisymm ((left_mass (μ:=α) (ν:=β) m l).trans_eq e) measureReal_nonneg
    have z : rest u v α β = 0 := Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp n)
    simpa only [z,zero_add] using reassemble m v α β
  have w := layer_plan A D' μ ν
  rwa [eq a b h,eq b a ((gap_symm ..).trans h)] at w

end
end CoulombR3.Section4.Matching
