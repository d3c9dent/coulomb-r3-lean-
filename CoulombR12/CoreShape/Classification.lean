import CoulombR12.CoreShape.Cubic
import CoulombR12.CoreShape.Simple

/-! Rank-two topology after pruning, with a disjoint partition of the surviving test edges. -/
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

structure Partition (G : SimpleGraph V) (E F H : Finset (Sym2 V)) : Prop where
  cover : G.edgeFinset = E ∪ (F ∪ H)
  ef : Disjoint E F
  eh : Disjoint E H
  fh : Disjoint F H

lemma parts {H : Finset (Sym2 V)} (h : Step G G.edgeFinset x y E A)
    (k : Step G A i j F H) : Partition G E F H := by
  have ⟨m,p⟩ := h.split
  have ⟨u,q⟩ := k.split
  rw [u] at m p
  have ⟨r,s⟩ := Finset.disjoint_union_right.mp p
  exact ⟨m,r,s,q⟩

/-- Two circuits meeting at one junction, a circuit at each end of a
connecting chain, or three arms with common endpoints. The displayed edge
sets partition the whole pruned graph. -/
def Shape (G : SimpleGraph V) : Prop :=
  (∃ x E F, G.degree x = 4 ∧ G.edgeFinset = E ∪ F ∧ Disjoint E F ∧
    Arm G x x E ∧ Arm G x x F) ∨
  (∃ x y E F H, Cubic G x y ∧ Partition G E F H ∧ Arm G x y E ∧
    ((Arm G x x F ∧ Arm G y y H) ∨ (Arm G x y F ∧ Arm G x y H)))

theorem classify (a : Active G S) (f : Full G S) : Shape G := by
  rcases junctions a f with ⟨x,_,q,u⟩|⟨x,_,y,_,ne,p,q,u⟩
  · obtain ⟨E,F,h,k⟩ := bouquet a f q u
    exact .inl ⟨x,E,F,q,h.split.1,h.split.2,h.arm,k⟩
  have b : Cubic G x y := by
    refine ⟨ne,p,q,fun z d => ?_⟩
    by_contra! t
    have := u z (in_active a (by omega)) t.1 t.2
    omega
  obtain ⟨E,A,F,H,h,k⟩ := three a f b
  right
  refine ⟨x,y,E,F,H,b,?_⟩
  rcases k with ⟨w,r⟩|⟨w,r⟩
  · exact ⟨parts h w,h.arm,.inl ⟨w.arm,r⟩⟩
  exact ⟨parts h w,h.arm,.inr ⟨w.arm,r⟩⟩

/-- All connected simple graphs of cycle rank two, with no restriction on
the number of original leaves, where the prescribed pruning removes only leaves. -/
theorem core (h : Twice G) :
    ∃ D T, Prune G Finset.univ D T ∧ Active D T ∧ Full D T ∧ Shape D := by
  obtain ⟨D,T,p,a,f⟩ := prune (start h)
  exact ⟨D,T,p,a,f,classify a f⟩

end
end CoulombR12.CoreShape
