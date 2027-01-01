import CoulombR12.CoreShape.Chain

/-! In a simple graph a return has length at least three and at most one of the parallel arms can be direct. Edge-disjoint arms have disjoint interiors. -/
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

lemma Chain.nonempty (h : Chain G x y E) : 0 < E.card := by
  obtain ⟨z,_,m⟩ := h.last
  exact Finset.card_pos.mpr ⟨_,m⟩

lemma Chain.direct (h : Chain G x y E) (q : E.card ≤ 1) : E = {s(x,y)} := by
  cases h with
  | tip _ => rfl
  | more c _ _ m =>
    rw [Finset.card_insert_of_notMem m] at q
    have := c.nonempty
    omega

theorem loop_length (h : Arm G x x E) : 3 ≤ E.card := by
  have c := h.trace
  cases c with
  | tip a => exact (a.ne rfl).elim
  | more c _ _ m =>
    rw [Finset.card_insert_of_notMem m]
    by_contra! small
    rw [c.direct (by omega)] at m
    exact m (Finset.mem_singleton.mpr Sym2.eq_swap)

theorem unique_direct (h : Arm G x y E) (k : Arm G x y F) (s : Disjoint E F) :
    2 ≤ E.card ∨ 2 ≤ F.card := by
  by_contra! small
  rw [h.trace.direct (by omega),k.trace.direct (by omega)] at s
  exact Finset.disjoint_left.mp s (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)

lemma touched (h : Arm G x y E) (p : 0 < n E i) (d : G.degree i = 2) :
    ports E i = ports G.edgeFinset i := by
  apply Finset.eq_of_subset_of_card_le (mono h.trace.sub)
  change n G.edgeFinset i ≤ n E i
  rw [all_edges,d]
  rcases h.allowed.full i d with t|t <;> omega

/-- Each used bivalent vertex is saturated on its own arm. A second
edge-disjoint arm, even with unrelated endpoints, cannot contain it. -/
theorem interior (h : Arm G x y E) (s : Disjoint E F) (sub : F ⊆ G.edgeFinset)
    (p : 0 < n E i) (d : G.degree i = 2) : n F i = 0 := by
  by_contra q
  obtain ⟨e,m⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero q)
  have u : e ∈ ports E i := by rw [touched h p d];exact mono sub m
  exact Finset.disjoint_left.mp s (Finset.mem_filter.mp u).1 (Finset.mem_filter.mp m).1

theorem overlap (h : Arm G x y E) (s : Disjoint E F) (sub : F ⊆ G.edgeFinset)
    (p : 0 < n E i) (q : 0 < n F i) (d : 2 ≤ G.degree i) : i = x ∨ i = y := by
  by_cases b : 3 ≤ G.degree i
  · by_contra! t
    rw [h.trace.count b,other t.1,other t.2] at p
    omega
  have := interior h s sub p (by omega)
  omega

/-- A prefix reaching a bivalent vertex has used precisely one of its two
incident edges. Taking the next edge saturates it, so it cannot be revisited. -/
theorem no_revisit (c : Chain G x y E) (b : 3 ≤ G.degree x) (d : G.degree y = 2)
    (a : G.Adj y z) (m : s(y,z) ∉ E) (t : Chain G x y A)
    (s : insert s(y,z) E ⊆ A) : False := by
  have p := le (x:=y) s
  rw [add_edge a.ne m,identity,other a.ne,c.pending b d,t.pending b d] at p
  omega

end
end CoulombR12.CoreShape
