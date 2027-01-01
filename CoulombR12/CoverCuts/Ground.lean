import CoulombR12.CoverCuts.Cuts

/-! A reducible vertex has one common interval. The same interval connects its two neighbours after deletion. -/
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

variable (s₀ : Splits L G S) (g : Ground (G.deleteIncidenceSet x) (S.erase x))
    (a : G.Adj x u) (b : G.Adj x v)
omit [Fintype V]
include s₀ g a b

lemma Splits.same (hx : x ∈ S) : L s(x,u) = L s(x,v) := by
  by_contra n
  obtain ⟨T,h,t⟩ := s₀ {x} (Finset.singleton_subset_iff.mpr hx) (L s(x,v))
  have r (z : V) (d : z ≠ x) : z ∉ T := by
    refine cut_off g h (fun i j ij a b => (t _ _ ij).mpr ?_) d
    intro _
    simp [a,b]
  have e := (t _ _ a).mpr (fun v => (n v).elim)
  have f := (t _ _ b).mp (by simp [e,r u a.ne.symm,r v b.ne.symm]) rfl
  exact b.ne ((Finset.mem_singleton.mp (f.mp (Finset.mem_singleton_self _))).symm)

lemma Splits.path (hx : x ∈ S) : Along L (G.deleteIncidenceSet x) (S.erase x) (L s(x,u)) u v := by
  intro A h t
  obtain ⟨T,r,p⟩ := s₀ A (h.trans (Finset.erase_subset ..)) (L s(x,u))
  have k (z : V) (d : z ≠ x) : z ∉ T :=
    cut_off g r (fun _ _ e i j => (p _ _ e).mpr
      (t _ _ (deleteIncidenceSet_adj.mpr ⟨e,i,j⟩))) d
  have m := p _ _ a
  have n := p _ _ b
  have i := s₀.same g a b hx
  simp only [i,forall_const,k u a.ne.symm,k v b.ne.symm] at m n
  have y : x ∉ A := fun v => Finset.notMem_erase _ _ (h v)
  tauto

end
end CoulombR12.CoverCuts
