import CoulombR3.Section4.MatchingTag
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Matching
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Type} [Fintype I] {A : X → I} {D' : Y → I}
    {q : Measure (X × Y)}


variable {ρ : Measure PhasePoint}

def mean (g : X → ℝ) (x : Fin n → X) := (∑ i, g (x i))/n
def frequency (E : Set PhasePoint) (x : State n) := mean (E.indicator (fun _ => 1)) x

def deviation (R : ℝ) (j : ℕ) (ρ : Measure PhasePoint) (x : State n) :=
  ∑ i, |frequency (cell (tag R j) i) x - ρ.real (cell (tag R j) i)|

lemma deviation_gap (R : ℝ) (j : ℕ) (ρ : Measure PhasePoint) (x : State n) :
    gap ((grid x R).left j) ((grid x R).right j) (uniform n) ρ = deviation R j ρ x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_indicator_one ((grid x R).ml j i),uniform_integral]
  congr 2

lemma level_zero [IsProbabilityMeasure ρ] [NeZero n] (x : State n) (R : ℝ) :
    gap ((grid x R).left 0) ((grid x R).right 0) (uniform n) ρ = 0 := by
  have uniq : Subsingleton (Cube 0) := (Fintype.card_le_one_iff_subsingleton).mp
    (by rw [cubes];norm_num)
  refine Finset.sum_eq_zero fun i _ => ?_
  have h {Z : Type} (f : Z → Cube 0) : cell f i = univ :=
    eq_univ_of_forall fun _ => Subsingleton.elim _ _
  rw [h,h,probReal_univ,probReal_univ,sub_self,abs_zero]

lemma valid (hp : 0 < R) (u : ∀ i, ‖x i‖ ≤ R) (v : confined ρ R) :
    (grid x R).Valid (fun i z => Quadratic.sq (x i) z) (uniform n) ρ := by
  intro i q _ r e
  have a : ∀ᵐ p ∂q, ‖p.2‖ ≤ R := ae_of_ae_map measurable_snd.aemeasurable
    ((ae_mono r) v)
  filter_upwards [a,e] with p l g
  exact tag_cost hp (u p.1) l g

lemma pulled {u : X → Z} {v : Y → W} {g : Z → W → ℝ} (hu : Measurable u)
    (hv : Measurable v) (hg : Measurable (uncurry g)) :
    Measurable (uncurry (fun x y => g (u x) (v y))) := hg.comp (hu.prodMap hv)

lemma pull_left {u : X → Z} {g : Z → Y → ℝ} (hu : Measurable u)
    (hg : Measurable (uncurry g)) :
    Measurable (uncurry (fun x => g (u x))) := pulled hu measurable_id hg

theorem dyadic [NeZero n] [IsProbabilityMeasure ρ]
    (hp : 0 < R) (u : ∀ i, ‖x i‖ ≤ R) (v : confined ρ R) (m : ℕ) :
    assign x ρ ≤ (∑ j ∈ Finset.range m, scale R j * deviation R (j+1) ρ x) + scale R m := by
  have mf := pull_left (measurable_of_finite x) sq_meas
  have w := (grid x R).partition_bound (F:=fun i => Quadratic.sq (x i))
    mf
    (fun i z => sq_nn (x i) z) (valid hp u v) (level_zero x R) m
  simp only [Grid.bill,deviation_gap] at w
  exact w

end
end CoulombR3.Section4.Matching
