import CoulombR3.Section4.MatchingScalar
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


abbrev Cube (j : ℕ) := (Fin 3 → Fin (2^j)) × (Fin 3 → Fin (2^j))

def tag (R : ℝ) (j : ℕ) (z : PhasePoint) : Cube j :=
  (fun i => digit R j (z.1 i),fun i => digit R j (z.2 i))

lemma tag_meas (R : ℝ) (j : ℕ) : Measurable (tag R j) := by
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i => (digit_meas R j).comp
      (show Measurable (fun z : PhasePoint => z.1 i) by fun_prop)
  exact Measurable.of_eval fun i => (digit_meas R j).comp
    (show Measurable (fun z : PhasePoint => z.2 i) by fun_prop)

lemma tag_part (R : ℝ) (j : ℕ) : Partition (tag R j) :=
  fun _ => measurableSet_eq_fun (tag_meas R j) measurable_const

lemma tag_parent (h : j ≤ m) (e : tag R m z = tag R m w) :
    tag R j z = tag R j w :=
  Prod.ext (funext fun i => digit_reduce h (congrFun (congrArg Prod.fst e) i))
    (funext fun i => digit_reduce h (congrFun (congrArg Prod.snd e) i))

lemma cubes (j : ℕ) : Fintype.card (Cube j) = (2^j)^6 := by
  simp only [Cube,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,←pow_add]

def scale (R : ℝ) (j : ℕ) := 6*(4*R/2^j)^2

lemma tag_cost (h : 0 < R) (u : ‖z‖ ≤ R) (v : ‖w‖ ≤ R)
    (e : tag R j z = tag R j w) :
    sq z w ≤ scale R j := by
  have d {z w : R3} (a : ‖z‖ ≤ R) (b : ‖w‖ ≤ R)
      (g : ∀ i, digit R j (z i) = digit R j (w i)) :
      ‖z-w‖^2 ≤ 3*(4*R/2^j)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have t (i : Fin 3) : ‖(z-w) i‖^2 ≤ (4*R/2^j)^2 := by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (digit_size h
        ((Real.norm_eq_abs (z i)) ▸ (PiLp.norm_apply_le z i).trans a)
        ((Real.norm_eq_abs (w i)) ▸ (PiLp.norm_apply_le w i).trans b) (g i)) 2
    apply (Finset.sum_le_sum (fun i _ => t i)).trans
    simp
  have a := d ((norm_fst_le z).trans u) ((norm_fst_le w).trans v)
    fun i => congrFun (congrArg Prod.fst e) i
  have b := d ((norm_snd_le z).trans u) ((norm_snd_le w).trans v)
    fun i => congrFun (congrArg Prod.snd e) i
  unfold Quadratic.sq scale
  linarith

def grid (x : State n) (R : ℝ) : Grid (Fin n) PhasePoint Cube where
  left j i := tag R j (x i)
  right := tag R
  ml _ _ := Set.toFinite _ |>.measurableSet
  mr := tag_part R
  refines h _ _ := tag_parent h
  price := scale R
  nn _ := by unfold scale; positivity

end
end CoulombR3.Section4.Matching
