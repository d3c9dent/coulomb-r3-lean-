import CoulombR12.CoverCuts.Fixed

/-! Projection of cuts gives a single cover interval on any retained simple ring. -/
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

open CoulombR3.Section3.TwoChords
variable (l : CoreGraph.Ring G)

lemma ring_adj (i : l.rim) : G.Adj i.val (l.circ.pred i).val :=
  l.walk.edges_subset_edgeSet (List.mem_toFinset.mp (l.in_arcs i))

lemma Splits.ring (s : Splits L G Finset.univ) :
    Splits L (outside G l.rimᶜ) l.rimᶜ := by
  refine (s.ground ?_).mono outside_le
  intro T a i hi j hj
  let v : l.rim := ⟨i,hi⟩
  obtain ⟨k,_,e⟩ := l.circ.reach v ⟨j,hj⟩
  have t (k : ℕ) : i ∈ T ↔ (l.circ.pred^[k] v).val ∈ T := by
    induction k with
    | zero => exact Iff.rfl
    | succ k ih =>
      rw [iterate_succ_apply']
      exact ih.trans (a _ (Subtype.property _) _ (Subtype.property _) (ring_adj l _))
  simpa only [e] using t k

lemma Splits.step (s : Splits L G Finset.univ) (i : l.rim) :
    L (l.label i) = L (l.label (l.circ.after i)) := by
  let c := l.circ
  obtain ⟨T,_,r⟩ := s {i.val} (Finset.subset_univ _) (L (l.label i))
  have h (j : l.rim) :
      (j.val ∈ T ↔ (c.pred j).val ∈ T) ↔ (L (l.label j) = L (l.label i) →
        (j = i ↔ c.pred j = i)) := by
    simpa only [Finset.mem_singleton,Subtype.val_inj,c,CoreGraph.Ring.label] using r _ _ (ring_adj l j)
  have d : ¬(i.val ∈ T ↔ (c.pred i).val ∈ T) :=
    fun t => c.ne i (((h i).mp t rfl).mp rfl)
  have t (k : ℕ) (m : k+1 < Fintype.card l.rim) :
      (c.pred i).val ∈ T ↔ (c.pred^[k+1] i).val ∈ T := by
    induction k with
    | zero => exact Iff.rfl
    | succ k ih =>
      rw [iterate_succ_apply']
      refine (ih (by omega)).trans ((h _).mpr (fun _ =>
        iff_of_false (c.no_return i (Nat.succ_pos k) (by omega)) ?_))
      rw [←iterate_succ_apply' c.pred (k+1) i]
      exact c.no_return i (by omega) m
  have u := c.size
  have p := t (Fintype.card l.rim - 2) (by omega)
  rw [c.last i (by omega)] at p
  by_contra b
  have z := (h (c.after i)).mpr fun e => (b e.symm).elim
  rw [c.before_after] at z
  exact d (p.trans z).symm

lemma Splits.arc (s : Splits L G Finset.univ) (i j : l.rim) :
    L (l.label i) = L (l.label j) := by
  obtain ⟨k,m,rfl⟩ := l.circ.reach i j
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',s.step l (l.circ.pred _),l.circ.after_before]
    exact ih (by omega)

end
end CoulombR12.CoverCuts
