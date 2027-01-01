import CoulombR12.CoverCuts.Second

/-! Every selection of edges in a finite forest is the boundary of some vertex set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CoverCuts
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3.TwoChords.CoreGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {i j k n : ℕ} {x y z u v w : V} {S T A F : Finset V} {e f : Sym2 V}
    {J I : Set ℝ} {L : Sym2 V → Set ℝ}

def boundary (A : Finset V) : Sym2 V → Prop :=
  Sym2.lift ⟨fun i j => ¬ (i ∈ A ↔ j ∈ A),fun _ _ => propext (not_congr iff_comm)⟩

omit [Fintype V] [DecidableEq V] in
@[simp] lemma boundary_pair (A : Finset V) (u v : V) :
    boundary A s(u,v) ↔ ¬(u ∈ A ↔ v ∈ A) := Iff.rfl

lemma single (h : G.IsAcyclic) (m : e ∈ G.edgeSet) :
    ∃ T : Finset V, ∀ i j, G.Adj i j → (boundary T s(i,j) ↔ s(i,j) = e) := by
  obtain ⟨⟨x,y⟩,rfl⟩ := e.exists_rep
  have br := isAcyclic_iff_forall_isBridge.mp h m
  let D := G.deleteEdges {s(x,y)}
  let T := Finset.univ.filter (D.Reachable x)
  have b (i : V) : i ∈ T ↔ D.Reachable x i := by simp [T]
  have xb := (b x).mpr Reachable.rfl
  have yb : y ∉ T := fun v => isBridge_iff.mp br ((b y).mp v)
  refine ⟨T,?_⟩
  intro i j ij
  rw [boundary_pair]
  constructor
  · intro f
    by_contra n
    have r : D.Adj i j := deleteEdges_adj.mpr ⟨ij,by simpa using n⟩
    exact f (by rw [b,b]; exact ⟨fun t => t.trans r.reachable,fun t => t.trans r.symm.reachable⟩)
  intro d
  rcases Sym2.eq_iff.mp d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto

lemma realize (h : G.IsAcyclic) (E : Finset (Sym2 V)) (s₀ : ↑E ⊆ G.edgeSet) :
    ∃ T : Finset V, ∀ i j, G.Adj i j → (boundary T s(i,j) ↔ s(i,j) ∈ E) := by
  induction E using Finset.induction_on with
  | empty => exact ⟨∅, fun _ _ _ => by simp⟩
  | @insert e E ne ih =>
    obtain ⟨A,r⟩ := ih (fun _ a => s₀ (Finset.mem_insert_of_mem a))
    obtain ⟨T,t⟩ := single h (s₀ (Finset.mem_insert_self e E))
    refine ⟨Finset.univ.filter (fun i => ¬(i ∈ A ↔ i ∈ T)),?_⟩
    intro i j a
    have p := r i j a
    have q := t i j a
    have z : s(i,j) = e → s(i,j) ∉ E := fun w => w.symm ▸ ne
    simp only [boundary_pair,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert] at p q ⊢
    tauto

end
end CoulombR12.CoverCuts
