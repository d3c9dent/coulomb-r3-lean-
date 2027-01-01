import CoulombR12.ExteriorBounds.Fees
import CoulombR12.CycleMix.Join

/-! Cyclic edges of the selected exterior support are away from the boundary and have a common initial speed. -/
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

open CycleMix (Active History)
abbrev ringSet (B : VlasovBackground) (A : Settings)
    (f : Sym2 (Fin n) → LocalEdge P) (I : Full n) :=
  cyclic (above I.spanningCoe (sums B A f P.t₁) ((n:ℝ)^A.ζ))

structure Record (D : Calibration B) (w : Coordinates.Range) (A : Settings)
    (Λ : Finset ℝ) (d M : ℝ) (f : Sym2 (Fin n) → LocalEdge P) : Prop where
  history : History D w A Λ d M P
  source : Lag.Source D w A Λ d M f

theorem Record.active (x : Record D w A Λ d M f) (h : e ∈ ringSet B A f I) :
    Active B A (f e) := by
  unfold ringSet at h
  rw [←x.history.data.size] at h
  have z := x.source.off h
  have b : P.N^A.ζ < Graph.total B A (f e) P.t₁ := (Lag.cyclic_info h).2
  have t := x.source.heavy z b
  exact ⟨z,b,t.2,t.1⟩

lemma inside (h : e ∈ ringSet B A f I) : e ∈ I.edgeSet := by
  have x := (Lag.cyclic_info h).1
  rwa [Subgraph.edgeSet_spanningCoe] at x

lemma separate (h : e ∈ ringSet B A (labels hn hc) I)
    (x : Insertion.EdgeBounds w B A ε H hn hc) (g : 2*ε ≤ A.ζ) (t : touching29 H e) : False := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact (Lag.cyclic_info h).2.not_ge ((x.touching e t).trans
    (Real.rpow_le_rpow_of_exponent_le h1 g))

structure Input (T : Twin P Q) (D : Calibration B) (w : Coordinates.Range) (A : Settings)
    (H : Full n) (Λ : Finset ℝ) (d M ε C : ℝ) : Prop where
  pair : Pair T D w A H Λ d M ε C
  lft : Record D w A Λ d M (l T)
  rht : Record D w A Λ d M (rgt T)
  margin : 2*ε ≤ A.ζ

namespace Input
variable (x : Input T D w A H Λ d M ε C)
include x

theorem agreement (ext : ∀ e ∈ I.edgeSet, outer H e)
    (h : e ∈ ringSet B A (l T) I ∪ ringSet B A (rgt T) I) :
    ¬Marks.marked B A.ψ (l T e) ∧ ¬Marks.marked B A.ψ (rgt T e) ∧
      (l T e).initialScale = (rgt T e).initialScale := by
  have j := Finset.mem_union.mp h
  have m := j.elim inside inside
  have ne : ¬e.IsDiag := by simpa using I.edgeSet_subset m
  have off := x.pair.agree ne
  have a : ¬Marks.marked B A.ψ (l T e) :=
    j.elim (fun p => (x.lft.active p).off) (fun p => mt off.mp (x.rht.active p).off)
  refine ⟨a,mt off.mpr a,?_⟩
  have i (v) (k : v ∈ e) : v ∉ H.verts := by
    intro g
    obtain ⟨q,l,r⟩ := ext _ m
    have t := Coordinates.touch (e:=e) ne (fun z => r (Subgraph.mem_verts_of_mem_edge z l)) ⟨v,k,g⟩
    exact j.elim (fun p => separate p x.pair.left.edge x.margin t)
      (fun p => separate p x.pair.right.edge x.margin t)
  obtain ⟨b,c⟩ := codes ne (fun v k => x.pair.outside v (i v k)) T
  exact Marks.coincide (T.l.size.trans T.r.size.symm) b c

end Input

end
end CoulombR12.ExteriorBounds
