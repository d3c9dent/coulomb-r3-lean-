import CoulombR12.Ordering.Marked
import CoulombR3.Section3.CoordinatesInner

/-! Data from two histories. The comparison only uses the common prefix and a fixed discrete record. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Insertion
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Sync
open Reduction.Blocks Diagonal Orbit Coordinates Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
variable {n k i j r z : ℕ} {N X Y d₀ δ M K ε η α β σ g h b a v : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {S : Set (Sym2 (Fin n))} {t : Pins.Times n}
    {D : Path (duration P Q) (Op (State n))} {L : Layout H.verts}
    {F R : SimpleGraph H.verts} {d : H.verts → ℕ} {e : Sym2 H.verts}
    {E J Z : Finset (Sym2 H.verts)} {l : List (Replay.Move H.verts)}
    {π : Plan H.verts} {W : CoordPowers z}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels

structure Inputs (T : Twin P Q) (w : Coordinates.Range) (cal : Calibration B)
    (A : Graph.Settings) (Λ : Finset ℝ) (k r : ℕ) (M K d₀ : ℝ) (H : Full n)
    (S : Set (Sym2 (Fin n))) (t : Pins.Times n) : Prop where
  first : Moments.Lane cal A w Λ d₀ M r P
  second : Moments.Lane cal A w Λ d₀ M r Q
  left : Moments.Sheet B A w r k d₀ M K H T.size T.l.one S t
  right : Moments.Sheet B A w r k d₀ M K H T.size T.r.one S t
  compare : Moments.Comparison cal A w n
  bounds : Ordering.Bounds w cal A k K d₀ n

structure Wires (T : Twin P Q) (B : VlasovBackground) (A : Graph.Settings)
    (H : Full n) (F R : SimpleGraph H.verts) (L : Layout H.verts) (t : Pins.Times n) : Prop where
  ac : F.IsAcyclic
  low : ∀ e ∈ R.edgeSet, Marks.marked B A.ψ (edge H T.size T.l.one e)
  listed : ∀ e ∈ F.edgeSet, e ∉ R.edgeSet → Twin.Listed L t e

namespace Inputs
variable (u : Inputs T w cal A Λ k r M K d₀ H S t)
include u

theorem weak_bill (mem : embedEdge H e ∈ H.edgeSet) (y : L.Bound T.ha D Y)
    (x : Ordering.cost B A H T.size T.l.one e ≤ P.N^(-a))
    (x' : Ordering.cost B A H T.size T.r.one e ≤ Q.N^(-a)) :
    L.Cost T.ha D (T.term e) 0 (4*(4*A.A*Real.log n*(n:ℝ)^(-a))) Y :=
  Twin.weak y mem ((Moments.removed (a:=a) u.first u.second u.compare le_rfl
    (edge H T.size T.l.one e) (edge H T.size T.r.one e)).1 x x')

theorem chord_bill (y : L.Bound T.ha D Y) (fit : L.Fits (duration P Q))
    (reg : (L.matrix T.ha D).det ≠ 0) (dyn : Dynamic D)
    (l : ∀ i ∈ E.erase e, Twin.Listed L t i)
    (h : Moments.Chord B A (Scales.lo w r j) H T.size T.l.one E e)
    (h' : Moments.Chord B A (Scales.lo w r j) H T.size T.r.one E e)
    (hj : j < w.J) (sz : E.card ≤ k) (s : synchronized H S E e) :
    L.Cost T.ha D (T.term e) 0 (4*(n:ℝ)^(-3*Scales.lo w r j/2)) Y := by
  have z := (Moments.syncmoment u.first u.second (u.bounds _ u.first.index j hj)
    u.left u.right h h' sz s s).2
  clear u
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [T.term_mk]
    exact Layout.LoopBill h.loop h.mem (τ:=fun f => pin (t (embedEdge H f)))
      (fun x y a => l _ a x y rfl) fit reg dyn y (T.dominates _ _ (Twin.distinct (h.inside h.mem))) z

end Inputs

end
end CoulombR12.Insertion
