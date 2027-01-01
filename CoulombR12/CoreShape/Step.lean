import CoulombR12.CoreShape.Trace

/-! An arm at a junction consumes two incidences for a return and one at either end for a crossing. The degree-four case gives exactly two loops. -/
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

/-- One complete arm and the remaining edges. -/
structure Step (G : SimpleGraph V) (A : Finset (Sym2 V)) (x y : V)
    (E F : Finset (Sym2 V)) : Prop where
  arm : Arm G x y E
  sub : E ⊆ A
  rest : F = A \ E
  valid : Allowed G F

theorem take (a : Active G S) (f : Full G S) (b : Allowed G A)
    (d : 3 ≤ G.degree x) (p : 0 < n A x) :
    ∃ y E F, Step G A x y E F := by
  obtain ⟨y,E,h,s⟩ := trace a f b d p
  exact ⟨y,E,_,h,s,rfl,b.sdiff h s⟩

theorem Step.split (h : Step G A x y E F) : A = E ∪ F ∧ Disjoint E F := by
  rw [h.rest,Finset.union_sdiff_of_subset h.sub]
  exact ⟨rfl,Finset.disjoint_left.mpr (fun _ u v => (Finset.mem_sdiff.mp v).2 u)⟩

theorem Step.use (h : Step G A x y E F) (q : 3 ≤ G.degree i) :
    n A i = n F i + δ i x + δ i y := by
  have p := h.arm.trace.count q
  have t := le (x:=i) h.sub
  rw [h.rest,remove h.sub]
  omega

lemma Step.ends (h : Step G A x y E F) : 0 < n A y := by
  rw [h.use h.arm.last,identity]
  omega

lemma Step.loop (h : Step G A x x E F) : n A x = n F x + 2 := by
  rw [h.use h.arm.first,identity]

lemma Step.cross (h : Step G A x y E F) (ne : x ≠ y) :
    n A x = n F x + 1 ∧ n A y = n F y + 1 := by
  constructor
  · rw [h.use h.arm.first,identity,other ne,add_zero]
  · rw [h.use h.arm.last,other ne.symm,identity,add_zero]

lemma Step.outside (h : Step G A x y E F) (q : 3 ≤ G.degree i) (ix : i ≠ x) (iy : i ≠ y) :
    n A i = n F i := by rw [h.use q,other ix,other iy,add_zero,add_zero]

theorem finish (a : Active G S) (f : Full G S) (h : Step G A x y E F)
    (zero : ∀ z, 3 ≤ G.degree z → n F z = 0) : Arm G x y A := by
  have eq := h.split.1
  rw [exhausted a f h.valid zero,Finset.union_empty] at eq
  rw [eq]
  exact h.arm

theorem final_loop (a : Active G S) (f : Full G S) (b : Allowed G A)
    (d : 3 ≤ G.degree x) (p : n A x = 2)
    (zero : ∀ z, 3 ≤ G.degree z → z ≠ x → n A z = 0) : Arm G x x A := by
  obtain ⟨y,E,F,h⟩ := take a f b d (by omega)
  have eq : y = x := by
    by_contra n
    exact (h.ends.ne' (zero y h.arm.last n))
  subst y
  apply finish a f h
  intro i q
  by_cases ne : i = x
  · subst i;have := h.loop;omega
  rw [← h.outside q ne ne, zero i q ne]

theorem bouquet (a : Active G S) (f : Full G S)
    (d : G.degree x = 4) (other : ∀ z ∈ S, z ≠ x → G.degree z = 2) :
    ∃ E F, Step G G.edgeFinset x x E F ∧ Arm G x x F := by
  obtain ⟨y,E,F,h⟩ := take (x:=x) a f (Allowed.all G) (by omega) (by rw [all_edges];omega)
  have only : ∀ z, 3 ≤ G.degree z → z ≠ x → False := by
    intro z q ne
    have := other z (in_active a (by omega)) ne
    omega
  have eq : y = x := by by_contra n;exact only y h.arm.last n
  subst y
  have u := h.loop
  rw [all_edges] at u
  exact ⟨E,F,h,final_loop a f h.valid h.arm.first (by omega)
    (fun z q ne => (only _ q ne).elim)⟩

end
end CoulombR12.CoreShape
