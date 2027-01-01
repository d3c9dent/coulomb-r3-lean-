import CoulombR3.Section2.DominantArms

/-! Rooted edge sets, with the root retained even for a remainder with no edges. -/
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

/-- Connectivity by closure under the chosen unoriented edges. The empty
remainder is allowed and has just its designated root. -/
def Reach (A : Finset (Sym2 V)) (r x : V) : Prop :=
  ∀ P : V → Prop, P r → (∀ u v, s(u,v) ∈ A → P u → P v) → P x

def Rooted (r : V) (A : Finset (Sym2 V)) : Prop :=
  ∀ x y, s(x,y) ∈ A → Reach A r x

theorem start : Reach A r r := fun _ hr _ => hr

lemma step (h : Reach A r x) (e : s(x,y) ∈ A) : Reach A r y :=
  fun p a b => b x y e (h p a b)

lemma incident (h : Rooted r A) (hne : A.Nonempty) : ∃ v, s(r,v) ∈ A := by
  obtain ⟨e,he⟩ := hne
  induction e using Sym2.ind with
  | _ u v =>
    by_contra hn
    have eq : u = r := h u v he (fun w => w = r) rfl (by
      intro a b hab ha
      exact (hn ⟨b,ha ▸ hab⟩).elim)
    exact hn ⟨v,eq ▸ he⟩

lemma attach (a : Rooted r C) (b : Rooted x D) :
    Rooted r (insert s(r,x) (C ∪ D)) := by
  intro u v huv P hr cl
  have hx := cl r x (Finset.mem_insert_self ..) hr
  rw [Finset.mem_insert,Finset.mem_union] at huv
  rcases huv with h|h|h
  · rcases Sym2.eq_iff.mp h with ⟨e,_⟩|⟨e,_⟩
    · exact e.symm ▸ hr
    · exact e.symm ▸ hx
  · exact a u v h P hr fun i j e =>
      cl i j (Finset.mem_insert_of_mem (Finset.mem_union_left _ e))
  · exact b u v h P hx fun i j e =>
      cl i j (Finset.mem_insert_of_mem (Finset.mem_union_right _ e))

end
end CoulombR12.PieceDetails
