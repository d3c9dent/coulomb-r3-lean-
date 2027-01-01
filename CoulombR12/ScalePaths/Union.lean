import CoulombR12.ScalePaths.Large

/-! A union estimate in real probability, requiring finiteness before converting each product expectation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ScalePaths
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 PathProduct ContactRules
variable {B : IntervalBackground} {C b N K D L R : ℝ} {J : Set ℝ} {k : ℕ}
    {X V Z U : ℝ → R3} {p q : Scales k} {w : Flags k}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {ι : Type} [Fintype ι]

def classEvent (B : IntervalBackground) (J : Set ℝ) (C b : ℝ) (X V Z U : ℝ → R3)
    (p q : ι → Scales k) (w : ι → Flags k) (E : Set (Sample k)) :=
  E ∪ ⋃ i : ι, big B J C b X V Z U (p i) (q i) (w i)

theorem by_class (bp : 0 < b) (mx : Measurable X) (mv : Measurable V)
    (mz : Measurable Z) (mu : Measurable U) (p q : ι → Scales k) (w : ι → Flags k)
    (E : Set (Sample k)) (A : ℝ) (short : (law B k).real E ≤ A)
    (fin : ∀ i, score B J C X V Z U (p i) (q i) (w i) ≠ ⊤) :
    (law B k).real (classEvent B J C b X V Z U p q w E) ≤
      A + ∑ i, b^(2*(k+1)) * (score B J C X V Z U (p i) (q i) (w i)).toReal := by
  unfold classEvent
  apply (measureReal_union_le _ _).trans
  refine add_le_add short ((measureReal_iUnion_fintype_le _).trans ?_)
  apply Finset.sum_le_sum
  intro i _
  let x := score B J C X V Z U (p i) (q i) (w i)
  have px := probability (B:=B) (J:=J) (C:=C) (p:=p i) (q:=q i) (w:=w i) bp mx mv mz mu
  have y : x ≠ ⊤ := by
    exact fin i
  have r := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top y) px
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at r
  exact r

end
end CoulombR12.ScalePaths
