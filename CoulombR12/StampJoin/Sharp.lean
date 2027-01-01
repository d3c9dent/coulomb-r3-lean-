import CoulombR12.StampJoin.Cost

/-! The explicit join constant in the revised proof. -/
open Set
open scoped BigOperators Classical Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.StampJoin
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m d : ℕ}
variable {H P Q : StampedSubgraph G (Fin m)}

/-- Full allocation as in l:join. The same 18d bound applies to each
part and to their total, since both individual excesses are nonnegative. -/
theorem lemma_join (p : P ≤ H) (q : Q ≤ H)
    (D : Disjoint (edgeFinset P) (edgeFinset Q))
    (u : edgeFinset H = edgeFinset P ∪ edgeFinset Q)
    (s : (Set.toFinite (P.sub.verts ∩ Q.sub.verts)).toFinset.card ≤ d) :
    ∃ a : Sym2 V → ℝ,
      (∀ e, 0 ≤ a e ∧ a e ≤ 2) ∧
      (∑ e ∈ edgeFinset H, a e = stampVariation H) ∧
      (∀ J : StampedSubgraph G (Fin m), J ≤ H →
        stampVariation J ≤ ∑ e ∈ edgeFinset J, a e) ∧
      |∑ e ∈ edgeFinset P, a e - stampVariation P| ≤ 18 * (d : ℝ) ∧
      |∑ e ∈ edgeFinset Q, a e - stampVariation Q| ≤ 18 * (d : ℝ) ∧
      |stampVariation H - stampVariation P - stampVariation Q| ≤ 18 * (d : ℝ) := by
  obtain ⟨a,b,_,e,l⟩ := stampVariation_edge_allocation H
  refine ⟨a,b,e,l,?_⟩
  have x := l _ p
  have y := l _ q
  rw [u,Finset.sum_union D] at e
  have z := excess p q u s
  rw [abs_of_nonneg (sub_nonneg.mpr x),abs_of_nonneg (sub_nonneg.mpr y),
    abs_of_nonneg (show 0 ≤ stampVariation H - stampVariation P - stampVariation Q by linarith)]
  exact ⟨by linarith,by linarith,z⟩

end
end CoulombR12.StampJoin
