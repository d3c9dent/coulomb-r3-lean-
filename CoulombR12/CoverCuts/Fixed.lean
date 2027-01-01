import CoulombR12.CoverCuts.Fundamental
import CoulombR3.Section3.RetainOrientation

/-! Grounding a connected set, including the fixed edge in the high case. -/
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

/-- A connected fixed set can be grounded without creating new conditions
on the interval labels. -/
lemma Splits.ground (s : Splits L G Finset.univ)
    (c : ∀ T : Finset V,
      (∀ i ∈ F, ∀ j ∈ F, G.Adj i j → (i ∈ T ↔ j ∈ T)) →
      ∀ i ∈ F, ∀ j ∈ F, (i ∈ T ↔ j ∈ T)) :
    Splits L G Fᶜ := by
  intro A a J
  obtain ⟨T,_,r⟩ := s A (Finset.subset_univ _) J
  have t := c T (fun i hi j hj d => (r _ _ d).mpr fun _ =>
    iff_of_false (fun m => Finset.mem_compl.mp (a m) hi)
      (fun m => Finset.mem_compl.mp (a m) hj))
  by_cases u : ∃ i ∈ F, i ∈ T
  · obtain ⟨i,h,m⟩ := u
    refine ⟨Tᶜ,fun j w => Finset.mem_compl.mpr fun v =>
      Finset.mem_compl.mp w ((t i h j v).mp m),?_⟩
    intro i j d
    simp only [Finset.mem_compl,←r i j d]
    tauto
  exact ⟨T,fun j w => Finset.mem_compl.mpr fun v => u ⟨j,v,w⟩,r⟩

lemma Splits.pair (s : Splits L G Finset.univ) (d : G.Adj x y) :
    Splits L (outside G ({x,y} : Finset V)ᶜ) ({x,y} : Finset V)ᶜ := by
  refine (s.ground ?_).mono outside_le
  intro T h i hi j hj
  have w := h x (by simp) y (by simp) d
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> tauto

theorem pair_rank (r : Twice G) (d : G.Adj x y) :
    Rooted (outside G ({x,y} : Finset V)ᶜ) ({x,y} : Finset V)ᶜ 2 ∧
      (live (outside G ({x,y} : Finset V)ᶜ) ({x,y} : Finset V)ᶜ).card ≤ 2 := by
  let F : Finset V := {x,y}
  have c : F.card = 2 := by simp [F,d.ne]
  have i : innerEdges G F = {s(x,y)} := by
    ext e
    obtain ⟨⟨a,b⟩,rfl⟩ := e.exists_rep
    simp only [inner_iff,F,Finset.mem_insert,Finset.mem_singleton,Sym2.eq_iff]
    constructor
    · rintro ⟨h,rfl|rfl,rfl|rfl⟩ <;> first | exact (h.ne rfl).elim | tauto
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨d,Or.inl rfl,Or.inr rfl⟩
    · exact ⟨d.symm,Or.inr rfl,Or.inl rfl⟩
  refine ⟨⟨(grounded r.conn (show x ∉ Fᶜ by simp [F])).out,fun _ _ a => a.2,?_⟩,?_⟩
  · have b := inner_count (G:=G) (A:=F)
    rw [i,Finset.card_singleton,r.count] at b
    have := Finset.card_add_card_compl F
    change (outside G Fᶜ).edgeFinset.card = Fᶜ.card + 2
    omega
  exact (Finset.card_le_card (show live (outside G Fᶜ) Fᶜ ⊆ F from
    fun i m => by simpa using (mem_live.mp m).1)).trans c.le

end
end CoulombR12.CoverCuts
