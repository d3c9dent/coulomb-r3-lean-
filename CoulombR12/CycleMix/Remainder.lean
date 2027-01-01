import CoulombR12.CycleMix.Trace

/-! On the complement of the main interval, use the secondary peak, or the primary peak when it was already small. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleMix
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition
open Passages Angles Graph
variable {N W H C A Q X Y J K Z R V U M F L ζ ξ z a b u v s : ℝ}

open Passages.Individual
variable {n : ℕ} {B : VlasovBackground} {D : Calibration B} {P P' : GroupSystem n}
    {w : Coordinates.Range} {b₀ : Settings} {p : LocalEdge P} {q : LocalEdge P'}
    {Λ : Finset ℝ} {d : ℝ} {I : Set ℝ}
attribute [local irreducible] Coordinates.Range.R Coordinates.Range.g

open CoulombR3.Section2.Background
open Passages.Mixed (Control)

namespace History
variable (x : History D w b₀ Λ d M P) (y : History D w b₀ Λ d M P')
include x

def window (B : VlasovBackground) (b₀ : Settings) (p : LocalEdge P) :=
  if Lag.high P b₀ p then Icc (centre p-cell B.T B.L0) (centre p+cell B.T B.L0) else ∅

def rest (B : VlasovBackground) (b₀ : Settings) (p : LocalEdge P) :=
  if Lag.high P b₀ p then secondary p (cell B.T B.L0) else primary p

omit x in
lemma measurable (B : VlasovBackground) (b₀ : Settings) (p : LocalEdge P) :
    MeasurableSet (window B b₀ p) := by unfold window; split <;> measurability

theorem primary_pos (p : LocalEdge P) : 0 < primary p :=
  (Marks.trace x.data.setup.h0 p).hpos (Marks.trace x.data.setup.h0 p).first_mem

theorem remains (z : ¬Marks.marked B b₀.ψ p) (i : Isolated B p b₀.ε) :
    rest B b₀ p ≤ 1 ∧ primary p * rest B b₀ p ≤ P.N^b₀.ζ := by
  have n := x.data.jump.one
  have f := x.data.facts p z i
  unfold rest
  split
  · refine ⟨f.cap.trans (Real.rpow_le_one_of_one_le_of_nonpos n (by linarith [b₀.pp])),
      f.product.trans (Real.rpow_le_rpow_of_exponent_le n x.room)⟩
  next h =>
    have r : primary p ≤ 1 := (le_of_not_ge h).trans
      (Real.rpow_le_one_of_one_le_of_nonpos n (by linarith [b₀.pp]))
    exact ⟨r,(mul_le_of_le_one_right (x.primary_pos p).le r).trans
      (r.trans (Real.one_le_rpow n x.z.le))⟩

theorem capped (i : Isolated B p b₀.ε) (me : MeasurableSet I)
    (l : I ⊆ Icc 0 P.t₁) (a : 0 ≤ A)
    (m : ∀ t ∈ I, height P.N p.initialScale (P.r p.left p.right) t ≤ A) :
    Control P.N p.initialScale (cost P.N) A (Repeat.radius p) I :=
  Mixed.control_of_cap (Centres.good (x.data.cert p i) rfl).law x.cash.side x.cash.cubic a me l m

theorem everywhere (i : Isolated B p b₀.ε) (me : MeasurableSet I) (l : I ⊆ Icc 0 P.t₁) :
    Control P.N p.initialScale (cost P.N) (primary p) (Repeat.radius p) I :=
  x.capped i me l (x.primary_pos p).le fun _ h => (Marks.trace x.data.setup.h0 p).maximum (l h)

theorem tail (i : Isolated B p b₀.ε) (me : MeasurableSet I)
    (l : I ⊆ Icc 0 P.t₁) (away : ∀ t ∈ I, t ∉ window B b₀ p) :
    Control P.N p.initialScale (cost P.N) (rest B b₀ p) (Repeat.radius p) I := by
  unfold rest
  split
  next h =>
    have tr := Marks.trace x.data.setup.h0 p
    apply x.capped i me l (tr.nonneg _)
    intro t ht
    apply tr.away (l ht)
    by_contra! u
    apply away t ht
    rw [window,ite_eq_left h]
    change |t-centre p| < _ at u
    exact ⟨by linarith [(abs_lt.mp u).1],by linarith [(abs_lt.mp u).2]⟩
  exact x.everywhere i me l

end History

end
end CoulombR12.CycleMix
