import CoulombR12.ExteriorBounds.Nonregular

/-! The extra and kept occurrences have different charges. The retained occurrence of an unmarked edge uses the unchanged integrand. -/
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

structure Paid (T : Twin P Q) (D : Calibration B) (w : Coordinates.Range) (A : Settings)
    (C : ℝ) (e : Sym2 (Fin n)) (p : Model (Pruning.cells B)) : Prop where
  small : e ∈ regular T B w A → ENNReal.ofReal ((n:ℝ)^w.σ) * p.extra (T.kE e) (duration P Q) ≤
      ENNReal.ofReal (uniformC D)
  cost : p.extra (T.kE e) (duration P Q) ≤ ENNReal.ofReal (uniformC D)
  bins : ∀ j, p.keep (T.kE e) (portion T B j) ≤ ENNReal.ofReal (Centres.bill T B A C e j)
  equal : ¬Marks.marked B A.ψ (l T e) →
    ∀ t, ENNReal.ofReal (p.factor ^ Pruning.cells B) * T.kE e t = T.kE e t

theorem fees (ne : ¬ e.IsDiag) (h : outer H e) :
    ∃ p, Paid T D w A C e p := by
  have n₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := T.size; omega)
  have np := zero_lt_one.trans_le n₁
  by_cases a : Marks.marked B A.ψ (l T e)
  · have b := (u.agree ne).mp a
    obtain ⟨p,c,g⟩ := Centres.pair (T:=T) (e:=e) u.left.data u.right.data a b
      (Real.one_le_rpow n₁ (show 0 ≤ 200*A.ψ by positivity [A.pp]))
      (Centres.cap u.left.data u.price a) (Centres.cap u.right.data u.price b)
    refine ⟨p,fun h => (h.1 a).elim,c.trans (ENNReal.ofReal_le_ofReal (le_max_left ..)),?_,
      fun z => (z a).elim⟩
    intro j
    exact (lintegral_mono_set inter_subset_left).trans
      (g.trans (ENNReal.ofReal_le_ofReal (u.artificial a b j)))
  have b := mt (u.agree ne).mpr a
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
    ∃ p : Sym2 (Fin n) → Model (Pruning.cells B), ∀ e ∈ I.edgeSet, Paid T D w A C e (p e) := by
  have at_edge (e) : ∃ p, e ∈ I.edgeSet → Paid T D w A C e p := by
    by_cases h : e ∈ I.edgeSet
    · obtain ⟨p,x⟩ := u.fees (by simpa using I.edgeSet_subset h) (ext e h)
      exact ⟨p,fun _ => x⟩
    exact ⟨Model.single _ 0,fun m => (h m).elim⟩
  choose p f using at_edge
  exact ⟨p,f⟩

end Pair

end
end CoulombR12.ExteriorBounds
