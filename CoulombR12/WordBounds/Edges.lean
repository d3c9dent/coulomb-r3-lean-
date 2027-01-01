import CoulombR12.WordBounds.Crossing

/-! Repeated edges and both stamp costs using only the marks on edges with an exterior endpoint. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WordBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open CoulombR3.Section1 ExteriorBounds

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
open Centres (Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n}
open Centres (Model bill adj adj_nn allowance portion)

open CycleMix (Active History)


attribute [local irreducible] Sync.size
variable {R : Rules (Fin n)} {m k : ℕ}

namespace Comparison
variable (u : Comparison T D w A H Λ d M ε C)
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

theorem fees (ne : ¬ e.IsDiag) (h : outer H e) :
    ∃ p, Pair.Paid T D w A C e p := by
  have n₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := T.size; omega)
  have np := zero_lt_one.trans_le n₁
  by_cases a : Marks.marked B A.ψ (l T e)
  · have b := (u.agree ne h).mp a
    obtain ⟨p,c,g⟩ := Centres.pair (T:=T) (e:=e) u.left.data u.right.data a b
      (Real.one_le_rpow n₁ (show 0 ≤ 200*A.ψ by positivity [A.pp]))
      (Centres.cap u.left.data u.price a) (Centres.cap u.right.data u.price b)
    refine ⟨p,fun h => (h.1 a).elim,c.trans (ENNReal.ofReal_le_ofReal (le_max_left ..)),?_,
      fun z => (z a).elim⟩
    intro j
    exact (lintegral_mono_set inter_subset_left).trans
      (g.trans (ENNReal.ofReal_le_ofReal (u.artificial a b j)))
  have b := mt (u.agree ne h).mpr a
  obtain ⟨p,c,g⟩ := Centres.ordinary T e B
  refine ⟨p,?_,?_,?_,fun _ => g⟩
  · intro r
    rw [c,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left r.2 (by positivity)).trans ?_)
    rw [← Real.rpow_add np,add_neg_cancel,Real.rpow_zero]
    exact Centres.uniformC_one D
  · rw [c]
    exact ENNReal.ofReal_le_ofReal (u.estimate ne h a).1
  intro j
  unfold Model.keep
  simp_rw [g]
  exact Centres.piece (T:=T) (e:=e) u.left.data u.right.data u.left.look u.right.look u.secant a b j

theorem choose (ext : ∀ e ∈ I.edgeSet, outer H e) :
    ∃ p : Sym2 (Fin n) → Model (Pruning.cells B), ∀ e ∈ I.edgeSet, Pair.Paid T D w A C e (p e) := by
  have at_edge (e) : ∃ p, e ∈ I.edgeSet → Pair.Paid T D w A C e p := by
    by_cases h : e ∈ I.edgeSet
    · obtain ⟨p,x⟩ := u.fees (by simpa using I.edgeSet_subset h) (ext e h)
      exact ⟨p,fun _ => x⟩
    exact ⟨Model.single _ 0,fun m => (h m).elim⟩
  choose p f using at_edge
  exact ⟨p,f⟩

end Comparison

end
end CoulombR12.WordBounds
