import CoulombR12.ExteriorBounds.Regular

/-! Incidence of nonregular exterior edges and the common cost of the two artificial block measures. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExteriorBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior
open Centres (Side Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n}
open Centres (Model bill adj adj_nn allowance portion)
namespace Pair
variable (u : Pair T D w A H Λ d M ε C)
include u

theorem nonregular (ext : ∀ e ∈ I.edgeSet, outer H e) :
    IsMatching (fun e f : Sym2 (Fin n) => e ≠ f ∧ ∃ v, v ∈ e ∧ v ∈ f)
      (I.edgeSet \ regular T B w A) := by
  have bad (e) (he : e ∈ I.edgeSet) (a : e ∉ regular T B w A) :
      l T e ∈ {p : LocalEdge P | Marks.marked B A.ψ p ∨ p ∈ Marks.matching D P w.p} := by
    by_cases h : Marks.marked B A.ψ (l T e)
    · exact Or.inl h
    exact Or.inr ((u.estimate (by simpa using I.edgeSet_subset he) (ext e he) h).2 a)
  have eq (e) (he : e ∈ I.edgeSet) :
      s((l T e).left,(l T e).right) = e := labels_spec _ _ _ (by simpa using I.edgeSet_subset he)
  rintro e ⟨he,ne⟩ f ⟨hf,nf⟩ ⟨h,v,m,wv⟩
  apply u.match_set _ (bad e he ne) _ (bad f hf nf)
  constructor
  · intro a; rw [← eq e he,← eq f hf,a] at h; exact h rfl
  rw [← eq e he] at m
  rw [← eq f hf] at wv
  simp only [Sym2.mem_iff] at m wv
  grind

theorem artificial (a : Marks.marked B A.ψ (l T e)) (b : Marks.marked B A.ψ (rgt T e))
    (j : Fin (blockCount n)) : allowance D A n ≤ bill T B A C e j := by
  have z : 0 ≤ A.A*Real.log n := by positivity [A.ap,u.price.ln]
  have x : allowance D A n ≤ A.A*Real.log n * adj B A T.size (l T) e j :=
    (Centres.bin u.left.data u.price a T.size j).trans
      (mul_le_mul_of_nonneg_left Centres.stamp_le z)
  have y : allowance D A n ≤ A.A*Real.log n * adj B A T.size (rgt T) e j :=
    (Centres.bin u.right.data u.price b T.size j).trans
      (mul_le_mul_of_nonneg_left Centres.stamp_le z)
  unfold Centres.bill
  rw [mul_assoc C, mul_assoc C]
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) u.secant.one)
  cases le_total (adj B A T.size (l T) e j) (adj B A T.size (rgt T) e j) with
  | inl h =>
    exact x.trans (mul_le_mul_of_nonneg_left
      ((Real.sqrt_mul_self adj_nn).symm.le.trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h adj_nn))) z)
  | inr h =>
    exact y.trans (mul_le_mul_of_nonneg_left
      ((Real.sqrt_mul_self adj_nn).symm.le.trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h adj_nn))) z)

end Pair

end
end CoulombR12.ExteriorBounds
