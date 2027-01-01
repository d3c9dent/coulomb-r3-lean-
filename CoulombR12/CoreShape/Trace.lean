import CoulombR12.CoreShape.Degree
import CoulombR12.CoreShape.Chain

/-! Take a longest available chain out of any prescribed junction. The end cannot be bivalent, and if all junctions are exhausted no edges remain. -/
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

lemma in_active (a : Active G S) (d : 0 < G.degree x) : x ∈ S := by
  obtain ⟨y,m⟩ := (G.degree_pos_iff_exists_adj x).mp d
  exact a.inside m

theorem trace (a : Active G S) (f : Full G S) (b : Allowed G A)
    (d : 3 ≤ G.degree x) (p : 0 < n A x) :
    ∃ y E, Arm G x y E ∧ E ⊆ A := by
  let L := A.powerset.filter fun E => ∃ y, Chain G x y E
  have nonempty : L.Nonempty := by
    obtain ⟨e,u⟩ := Finset.card_pos.mp p
    obtain ⟨y,_,m⟩ := from_port u
    exact ⟨{s(x,y)},Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.singleton_subset_iff.mpr m),y,.tip (edge_iff.mp (b.sub m))⟩⟩
  obtain ⟨E,h,maxi⟩ := Finset.exists_max_image L Finset.card nonempty
  obtain ⟨s,y,c⟩ := Finset.mem_filter.mp h
  have ss := Finset.mem_powerset.mp s
  refine ⟨y,E,⟨c,d,?_⟩,ss⟩
  obtain ⟨i,m,_⟩ := c.last
  have two := f _ (a.inside m.symm)
  by_contra! small
  have dy : G.degree y = 2 := by omega
  have one := c.pending d dy
  have lt : (ports E y).card < (ports A y).card := by
    change n E y < n A y
    have := le (x:=y) ss
    rcases b.full y dy with t|t <;> omega
  obtain ⟨e,u,v⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  obtain ⟨z,rfl,w⟩ := from_port u
  have fresh : s(y,z) ∉ E := fun k => v (Finset.mem_filter.mpr ⟨k,by simp⟩)
  have bound := maxi (insert s(y,z) E) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset w ss),z,
      c.more dy (edge_iff.mp (b.sub w)) fresh⟩)
  rw [Finset.card_insert_of_notMem fresh] at bound
  omega

/-- A saturated vertex has no incident edge outside A. -/
lemma saturated (b : Allowed G A) (d : n A x = G.degree x) (h : G.Adj x y) :
    s(x,y) ∈ A := by
  have eq : ports A x = ports G.edgeFinset x :=
    Finset.eq_of_subset_of_card_le (mono b.sub) (by
      change n G.edgeFinset x ≤ n A x
      rw [all_edges,d])
  have m : s(x,y) ∈ ports A x := by
    rw [eq]
    exact Finset.mem_filter.mpr ⟨edge_iff.mpr h,by simp⟩
  exact (Finset.mem_filter.mp m).1

/-- A remaining cycle made solely of degree-two vertices would have no edge
to a junction in the original connected core. -/
theorem exhausted (a : Active G S) (f : Full G S) (b : Allowed G A)
    (zero : ∀ x, 3 ≤ G.degree x → n A x = 0) :
    A = ∅ := by
  obtain ⟨z,m,d⟩ := positive_term (G:=G) (S:=S) (by rw [excess a f];decide)
  let T := S.filter fun i => 0 < n A i
  have sub : T ⊆ S.erase z := by
    intro i u
    have ⟨v,p⟩ := Finset.mem_filter.mp u
    exact Finset.mem_erase.mpr ⟨by rintro rfl; have := zero _ d;omega,v⟩
  by_contra ne
  obtain ⟨e,t⟩ := Finset.ne_empty_iff_nonempty.mp ne
  obtain ⟨⟨u,v⟩,rfl⟩ := e.exists_rep
  have mt : u ∈ T := Finset.mem_filter.mpr ⟨a.inside (edge_iff.mp (b.sub t)),incident t⟩
  obtain ⟨i,mi,j,mj,h⟩ := a.links z m T sub ⟨_,mt⟩
  have ⟨si,p⟩ := Finset.mem_filter.mp mi
  have q : G.degree i = 2 := by
    have := f _ si
    by_contra ne
    have := zero i (by omega)
    omega
  have cap : n A i = G.degree i := by rcases b.full i q with l|l <;> omega
  have mm : s(j,i) ∈ A := Sym2.eq_swap ▸ saturated b cap h
  exact mj (Finset.mem_filter.mpr ⟨a.inside h.symm,incident mm⟩)

end
end CoulombR12.CoreShape
