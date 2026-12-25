import CoulombR3.Section4.MatchingCells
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


def slice (A : X → I) (D : Y → I) (μ : Measure X) (ν : Measure Y) :=
  portion A μ (fun i => ν (cell D i))

def layer (A : X → I) (D : Y → I) (μ : Measure X) (ν : Measure Y) :=
  Measure.sum fun i => (max (μ (cell A i)) (ν (cell D i)))⁻¹ •
    (μ.restrict (cell A i)).prod (ν.restrict (cell D i))

lemma layer_plan (A : X → I) (D : Y → I) (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Plan (slice A D μ ν) (slice D A ν μ) (layer A D μ ν) := by
  unfold slice portion layer
  constructor
  · rw [Measure.map_sum measurable_fst.aemeasurable]
    congr 1
    funext i
    rw [Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_fst_prod,Measure.restrict_apply_univ,
      smul_smul]
  rw [Measure.map_sum measurable_snd.aemeasurable]
  congr 1
  funext i
  rw [Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_snd_prod,Measure.restrict_apply_univ,
    smul_smul,max_comm]

lemma layer_same (a : Partition A) (b : Partition D') (μ : Measure X) (ν : Measure Y) :
    ∀ᵐ p ∂layer A D' μ ν, A p.1 = D' p.2 := by
  apply Measure.ae_sum_iff.mpr
  intro i
  apply Measure.smul_absolutelyContinuous.ae_le
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (a i)),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (b i))] with p h k
  exact Eq.trans h (Eq.symm k)

def rest (A : X → I) (D : Y → I) (μ : Measure X) (ν : Measure Y) :=
  μ - slice A D μ ν

lemma slice_le (a : Partition A) (D : Y → I) (μ : Measure X) (ν : Measure Y) :
    slice A D μ ν ≤ μ := portion_le a _ _

lemma rest_le (A : X → I) (D : Y → I) (μ : Measure X) (ν : Measure Y) :
    rest A D μ ν ≤ μ := Measure.sub_le

instance finite_rest (A : X → I) (D : Y → I) (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] : IsFiniteMeasure (rest A D μ ν) :=
  isFiniteMeasure_of_le μ (rest_le A D μ ν)

lemma reassemble (a : Partition A) (D : Y → I) (μ : Measure X)
    [IsFiniteMeasure μ] (ν : Measure Y) :
    rest A D μ ν + slice A D μ ν = μ := by
  have := isFiniteMeasure_of_le μ (slice_le a D μ ν)
  exact Measure.sub_add_cancel_of_le (slice_le a D μ ν)

lemma full_cell [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a : Partition A) {i : I} (h : μ (cell A i) ≤ ν (cell D' i)) :
    (rest A D' μ ν).real (cell A i) = 0 := by
  have := isFiniteMeasure_of_le μ (slice_le a D' μ ν)
  have eq : slice A D' μ ν (cell A i) = μ (cell A i) :=
    portion_full a (d:=fun j => ν (cell D' j)) h (measure_ne_top _ _)
  have r := congrArg (fun m : Measure X => m.real (cell A i)) (reassemble a D' μ ν)
  rw [measureReal_add_apply] at r
  simp only [Measure.real_def,eq] at r
  exact add_right_cancel (r.trans (zero_add _).symm)

end
end CoulombR3.Section4.Matching
