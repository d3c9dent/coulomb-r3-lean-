import CoulombR3.Section4.QuadraticLower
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


def cell (A : X → I) (i : I) := {x | A x = i}
def Partition (A : X → I) := ∀ i, MeasurableSet (cell A i)

lemma distinct (A : X → I) : Pairwise (Disjoint on cell A) := by
  intro i j ne
  exact disjoint_left.mpr fun _ a b => ne (Eq.trans (Eq.symm a) b)

lemma cover (A : X → I) : (⋃ i, cell A i) = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr ⟨A x,rfl⟩

lemma all (m : Partition A) (μ : Measure X) :
    Measure.sum (fun i => μ.restrict (cell A i)) = μ := by
  rw [← Measure.restrict_iUnion (distinct A) m,cover,Measure.restrict_univ]

lemma cell_sum (m : Partition A) [IsFiniteMeasure μ] :
    ∑ i, μ.real (cell A i) = μ.real univ := by
  rw [←cover A,measureReal_iUnion_fintype (distinct A) m]

def portion (A : X → I) (μ : Measure X) (d : I → ℝ≥0∞) :=
  Measure.sum fun i => ((max (μ (cell A i)) (d i))⁻¹ * d i) • μ.restrict (cell A i)

lemma portion_le (m : Partition A) (μ : Measure X) (d : I → ℝ≥0∞) :
    portion A μ d ≤ μ := by
  apply Measure.le_iff.mpr
  intro E h
  apply le_trans _ (congrArg (fun u : Measure X => u E) (all m μ)).le
  unfold portion
  rw [Measure.sum_apply _ h,Measure.sum_apply _ h,tsum_fintype,tsum_fintype]
  apply Finset.sum_le_sum
  intro i _
  rw [smul_apply,smul_eq_mul]
  exact mul_le_of_le_one_left (bot_le) ((mul_le_mul_right (le_max_right (μ (cell A i)) (d i)) _).trans
    (ENNReal.inv_mul_le_one _))

lemma portion_full [IsFiniteMeasure μ] (m : Partition A) {d : I → ℝ≥0∞} {i : I}
    (h : μ (cell A i) ≤ d i) (hd : d i ≠ ⊤) :
    portion A μ d (cell A i) = μ (cell A i) := by
  apply le_antisymm (portion_le m μ d _)
  by_cases e : d i = 0
  · exact h.trans (e.le.trans (bot_le))
  rw [portion,Measure.sum_apply _ (m i),tsum_fintype]
  apply le_trans _ (Finset.single_le_sum (f:=fun j =>
    (((max (μ (cell A j)) (d j))⁻¹*d j) • μ.restrict (cell A j)) (cell A i))
      (fun _ _ => bot_le) (Finset.mem_univ i))
  rw [max_eq_right h,ENNReal.inv_mul_cancel e hd,one_smul,Measure.restrict_apply (m i),
    inter_self]

end
end CoulombR3.Section4.Matching
