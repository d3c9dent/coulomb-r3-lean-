import CoulombR12.CoreShape.Prune

/-! The excess degree sum is two. Thus the pruned graph has one degree-four vertex or two distinct degree-three vertices, with all remaining active vertices bivalent. -/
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

def extra (G : SimpleGraph V) (x : V) := G.degree x - 2

theorem excess (a : Active G S) (f : Full G S) :
    ∑ x ∈ S, extra G x = 2 := by
  have d : (∑ x ∈ S, G.degree x) = ∑ x, G.degree x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ h
    by_contra ne
    obtain ⟨j,b⟩ := (G.degree_pos_iff_exists_adj i).mp (Nat.pos_of_ne_zero ne)
    exact h (a.inside b)
  have y : (∑ x ∈ S, extra G x) + 2*S.card = ∑ x, G.degree x := by
    rw [←d,mul_comm,←smul_eq_mul,←Finset.sum_const,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x m => Nat.sub_add_cancel (f x m)
  have u : ∑ x, G.degree x = 2 * G.edgeFinset.card := by
    convert G.sum_degrees_eq_twice_card_edges using 1; congr!
  rw [u,a.count] at y
  omega

lemma positive_term (h : 0 < ∑ x ∈ S, extra G x) :
    ∃ x ∈ S, 3 ≤ G.degree x := by
  by_contra! bad
  have z := Finset.sum_eq_zero (s:=S) (f:=extra G) (fun x m => by
    have := bad x m
    unfold extra
    omega)
  omega

lemma at_most (m : x ∈ S) :
    extra G x ≤ ∑ y ∈ S, extra G y :=
  Finset.single_le_sum (f:=extra G) (fun _ _ => Nat.zero_le _) m

theorem junctions (a : Active G S) (f : Full G S) :
    (∃ x ∈ S, G.degree x = 4 ∧ ∀ z ∈ S, z ≠ x → G.degree z = 2) ∨
    (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.degree x = 3 ∧ G.degree y = 3 ∧
      ∀ z ∈ S, z ≠ x → z ≠ y → G.degree z = 2) := by
  have e := excess a f
  obtain ⟨x,hx,p⟩ := positive_term (G:=G) (S:=S) (by omega)
  rw [← Finset.add_sum_erase _ _ hx,extra] at e
  by_cases l : G.degree x = 4
  · refine .inl ⟨x,hx,l,fun z n ne => ?_⟩
    have t := at_most (G:=G) (Finset.mem_erase.mpr ⟨ne,n⟩)
    rw [extra] at t
    have := f z n
    omega
  have d : G.degree x = 3 := by omega
  obtain ⟨y,m,q⟩ := positive_term (G:=G) (S:=S.erase x) (by omega)
  have ⟨yx,hy⟩ := Finset.mem_erase.mp m
  rw [← Finset.add_sum_erase _ _ m,extra] at e
  refine .inr ⟨x,hx,y,hy,yx.symm,d,by omega,fun z n ne ny => ?_⟩
  have t := at_most (G:=G) (Finset.mem_erase.mpr ⟨ny,Finset.mem_erase.mpr ⟨ne,n⟩⟩)
  rw [extra] at t
  have := f z n
  omega

end
end CoulombR12.CoreShape
