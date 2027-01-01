import CoulombR12.ScheduleDetails.Inside

/-! Each individual step at its actual list index is weak, or has no weak candidate and two degree-two blocks. Inward neighboring edges and the common-edge root are read on the final forest. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.ScheduleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph Sync Reduction Reduction.Blocks
open MaximalForest
set_option synthInstance.maxSize 8192
variable {V : Type} [Fintype V] {D M G U : SimpleGraph V}
  {w v : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ} {N : ℝ} {a b γ : ℕ → ℝ}
  {B T : Finset (Live D M)} {i j : ℕ} {o : Option M.ConnectedComponent}
  {z : M.ConnectedComponent → V} {S K : Finset (Live D M)}
  {L : List (Sym2 V)} {Q : List (M.ConnectedComponent × Live D M)}
attribute [local instance high] bindEq

def enters (U M : SimpleGraph V) (ρ : V → V) (v : M.ConnectedComponent) (e : Sym2 V) :=
  e ∈ U.edgeSet ∧ ∃ x y, s(x,y) = e ∧ M.connectedComponentMk y = v ∧
    (U.deleteEdges {e}).Reachable (ρ y) x

def ordered (D M U : SimpleGraph V) (ρ : V → V)
    (o : Option M.ConnectedComponent) (v : Sym2 V → ℝ) (a b : ℕ → ℝ)
    (i : ℕ) (S : Finset (Live D M)) (e : Live D M) :=
  Core left right o S ∧ e ∈ S ∧
    (v e.val ≤ a i ∨
      ((∀ f ∈ S, a i < v f.val) ∧ v e.val ≤ b i ∧
       left e ≠ right e ∧ degAt left right S (left e) = 2 ∧
       degAt left right S (right e) = 2 ∧
       ∃ f g : Live D M,
         Leaf left right o (S.erase e) (left e) f ∧ Leaf left right o (S.erase e) (right e) g ∧
         enters U M ρ (left e) f.val ∧
          ((f ≠ g ∧ enters U M ρ (right e) g.val) ∨
           (f = g ∧ M.connectedComponentMk (ρ (pick (right e))) = right e))))

theorem single {ρ : V → V} {C : List (Live D M)}
    (r : RootRun D M o v a b (fun u => ρ (pick u)) i S C Q K)
    (orient : ∀ u e, (u,e) ∈ Q → enters U M ρ u e.val) :
    ∀ l : ℕ, ∀ h : l < C.length, ∃ A, ordered D M U ρ o v a b (i+l) A C[l] := by
  induction r with
  | done _ _ => simp
  | @next S i e J K L C R core force _ root _ ih =>
    intro l h
    cases l with
    | zero =>
      rw [Nat.add_zero,List.getElem_cons_zero]
      refine ⟨S,core,?_⟩
      rcases force with ⟨m,u⟩ | ⟨no,ord,u,f,g,Y,x,y,s⟩
      · exact ⟨m,.inl u⟩
      refine ⟨ord.1,.inr ⟨no,u,ord.2.1,ord.2.2.1,ord.2.2.2.1,f,g,x,y,?_,?_⟩⟩
      · apply orient
        rcases s with ⟨_,rfl,_⟩|⟨_,rfl⟩ <;> simp
      · rcases s with ⟨rfl,_,_⟩|⟨ne,rfl⟩
        · exact .inr ⟨rfl,root ord no _ x y⟩
        · exact .inl ⟨ne,orient _ _ (by simp)⟩
    | succ j =>
      rw [List.getElem_cons_succ, show i + (j+1) = i+1+j by omega]
      exact ih (fun u f m => orient u f (List.mem_append_right _ m)) j (by simpa using h)

end
end CoulombR12.ScheduleDetails
