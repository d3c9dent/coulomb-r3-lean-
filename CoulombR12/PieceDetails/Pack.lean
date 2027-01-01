import CoulombR12.PieceDetails.Cover

/-! Finish a piece as soon as the distinguished-edge count reaches g. The incoming edge contributes at most one. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PieceDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph

variable {V : Type*} {A B C D : Finset (Sym2 V)} {r x y : V} {g : ℕ}

def charge (F : Finset (Sym2 V)) (e : Sym2 V) : ℕ := if e ∈ F then 1 else 0

def mass (F A : Finset (Sym2 V)) : ℕ := ∑ e ∈ A, charge F e

def Done (F : Finset (Sym2 V)) (g : ℕ) (A : Finset (Sym2 V)) :=
  (∃ v, Rooted v A) ∧ g ≤ mass F A ∧ mass F A ≤ 2*g

lemma bound {F S T : Finset (Sym2 V)} (hs : mass F S < g) (ht : mass F T < g)
    {e : Sym2 V} (ne : e ∉ S ∪ T) (dis : Disjoint S T) :
    mass F (insert e (S ∪ T)) ≤ 2*g := by
  have one : charge F e ≤ 1 := by unfold charge; split <;> omega
  unfold mass at *
  rw [Finset.sum_insert ne,Finset.sum_union dis]
  omega

theorem pieces (F : Finset (Sym2 V)) (g : ℕ) (hg : 0 < g) (r : V)
    (A : Finset (Sym2 V)) (hr : Rooted r A) :
    ∃ (S : Finset (Sym2 V)) (L : Parts V), Covers A (S::L) ∧
      Rooted r S ∧ mass F S < g ∧ ∀ U ∈ L, Done F g U := by
  by_cases h : A.Nonempty
  · obtain ⟨x,C,D,hc,hd,dis,ne,e,lc,ld⟩ := split hr h
    obtain ⟨S,L,cs,rs,ms,ls⟩ := pieces F g hg r C hc
    obtain ⟨T,M,dt,rt,mt,lt⟩ := pieces F g hg x D hd
    have a := cs.sub S (by simp)
    have b := dt.sub T (by simp)
    let W := insert s(r,x) (S ∪ T)
    have rho : Rooted r W := attach rs rt
    have sum : Covers A (W::(L++M)) := e.symm ▸ merge cs dt dis ne
    have rest : ∀ U ∈ L++M, Done F g U := by
      intro U hu
      exact (List.mem_append.mp hu).elim (ls U) (lt U)
    by_cases big : g ≤ mass F W
    · have top : mass F W ≤ 2*g := bound ms mt
        (fun hu => ne (Finset.union_subset_union a b hu)) (Disjoint.mono a b dis)
      refine ⟨∅,W::(L++M),reset sum,?_,by simpa [mass] using hg,?_⟩
      · intro u v h
        simp at h
      · intro U hu
        rcases List.mem_cons.mp hu with rfl|hu
        · exact ⟨⟨r,rho⟩,big,top⟩
        · exact rest U hu
    · exact ⟨W,L++M,sum,rho,lt_of_not_ge big,rest⟩
  · refine ⟨A,[],singleton A,hr,?_,by simp⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simpa [mass] using hg
termination_by A.card

end
end CoulombR12.PieceDetails
