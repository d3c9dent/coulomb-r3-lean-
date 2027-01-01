import CoulombR12.CoreShape.Ports

/-! Incidence parity prevents a second visit to an internal vertex. A completed arm can be removed while preserving the two-or-zero rule. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CoreShape
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

set_option linter.unusedSectionVars false
open SimpleGraph CoulombR3.Section3.TwoChords.CoreGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z i j : V} {S T : Finset V} {E A F : Finset (Sym2 V)}
    {e : Sym2 V}

/-- Trace an edge-simple chain, continuing only at vertices of degree two. -/
inductive Chain (G : SimpleGraph V) (x : V) : V → Finset (Sym2 V) → Prop
  | tip {y : V} : G.Adj x y → Chain G x y {s(x,y)}
  | more {y z : V} {E : Finset (Sym2 V)} :
      Chain G x y E → G.degree y = 2 → G.Adj y z → s(y,z) ∉ E →
      Chain G x z (insert s(y,z) E)

lemma Chain.sub (c : Chain G x y E) : E ⊆ G.edgeFinset := by
  induction c with
  | tip a => exact Finset.singleton_subset_iff.mpr (edge_iff.mpr a)
  | more _ _ a _ ih => exact Finset.insert_subset (edge_iff.mpr a) ih

lemma Chain.last (c : Chain G x y E) : ∃ z, G.Adj z y ∧ s(z,y) ∈ E := by
  cases c with
  | tip a => exact ⟨_,a,Finset.mem_singleton_self _⟩
  | more _ _ a _ => exact ⟨_,a,Finset.mem_insert_self ..⟩

theorem Chain.count (c : Chain G x y E) (d : 3 ≤ G.degree i) :
    n E i = δ i x + δ i y := by
  induction c with
  | tip a => exact atom a.ne _
  | @more y z E _ b a m ih =>
    have ne : i ≠ y := by rintro rfl; omega
    rw [add_edge a.ne m,ih,other ne,add_zero,add_zero]

theorem Chain.parity (c : Chain G x y E) (b : 3 ≤ G.degree x) (d : G.degree i = 2) :
    n E i % 2 = δ i y := by
  have ne : i ≠ x := by rintro rfl; omega
  induction c with
  | tip a =>
    rw [atom a.ne,other ne,zero_add]
    unfold δ
    split <;> decide
  | @more y z E _ _ a m ih =>
    rw [add_edge a.ne m]
    unfold δ at ih ⊢
    split_ifs at * <;> omega

theorem Chain.pending (c : Chain G x y E) (b : 3 ≤ G.degree x) (d : G.degree y = 2) :
    n E y = 1 := by
  have p := c.parity b d
  rw [identity] at p
  have := upper (x:=y) c.sub
  omega

structure Arm (G : SimpleGraph V) (x y : V) (E : Finset (Sym2 V)) : Prop where
  trace : Chain G x y E
  first : 3 ≤ G.degree x
  last : 3 ≤ G.degree y

structure Allowed (G : SimpleGraph V) (A : Finset (Sym2 V)) : Prop where
  sub : A ⊆ G.edgeFinset
  full : ∀ i, G.degree i = 2 → n A i = 0 ∨ n A i = 2

lemma Allowed.all (G : SimpleGraph V) : Allowed G G.edgeFinset :=
  ⟨fun _ h => h,fun i d => Or.inr ((all_edges G i).trans d)⟩

lemma Arm.allowed (h : Arm G x y E) : Allowed G E := by
  refine ⟨h.trace.sub,fun i d => ?_⟩
  have p := h.trace.parity h.first d
  have ne : i ≠ y := by rintro rfl; have := h.last; omega
  rw [other ne] at p
  have := upper (x:=i) h.trace.sub
  omega

lemma Allowed.sdiff (a : Allowed G A) (h : Arm G x y E) (s : E ⊆ A) :
    Allowed G (A \ E) := by
  refine ⟨Finset.sdiff_subset.trans a.sub,fun i d => ?_⟩
  rw [remove s]
  rcases a.full i d with p|p <;> rcases h.allowed.full i d with q|q <;> omega

end
end CoulombR12.CoreShape
