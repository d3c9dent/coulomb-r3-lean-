import CoulombR3.Section3.WordsBridge
import CoulombR12.Repetition.Multiplier

/-! Sorted assignments for the kept times, using the ATG spanning-graph comparison. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Lag
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Sync Repetition
open Reduction.Blocks
variable {V : Type} [Fintype V] {D G : SimpleGraph V} {R k n : ℕ}
    {M A B b ε x : ℝ} {q : Sym2 V → ℝ → ℝ} {h τ s w : Sym2 V → ℝ} {a : Multiplier V}

def Payment (D : G.Subgraph) (w : Sym2 V → ℝ) (m : Multiplier V) (R : ℕ) (M : ℝ)
    (U : Finset (Sym2 V)) :=
  ∀ {n : ℕ} (s : Sym2 V → ℝ) (E : Fin n → Sym2 V), Sorted D.spanningCoe s E →
    ∀ J, Shortest (gap (s ∘ E)) R J →
    (∏ j ∈ J, min 1 (M * gap (s ∘ E) j)) ≤
      capFactor M w (⊤ : D.spanningCoe.Subgraph) * ∏ e ∈ U, m.val e (s e)

lemma kept {D : G.Subgraph} {w : Sym2 V → ℝ} {m : Multiplier V} {R : ℕ} {M_cap : ℝ}
    {U : Finset (Sym2 V)} (hw : ∀ e, 0 ≤ w e) (hm : 0 < M_cap)
    (law : Payment D w m R M_cap U) (t : (Set.toFinite D.edgeSet).toFinset → ℝ) :
      let D_e := (Set.toFinite D.edgeSet).toFinset
      let eFin : Fin D_e.card ≃ D_e := (Fintype.equivFinOfCardEq (Fintype.card_coe D_e)).symm
      let sv : Fin D_e.card → ℝ := (fun i => t (eFin i)) ∘ Tuple.sort (fun i => t (eFin i))
      let d : Fin (D_e.card - 1) → ℝ := fun p => sv ⟨p.val + 1, by omega⟩ - sv ⟨p.val, by omega⟩
      let s_ext : Sym2 V → ℝ := fun e => if h : e ∈ D_e then t ⟨e, h⟩ else 0
      (∏ p ∈ shortestGapSet R (D_e.card - 1) d, min 1 (M_cap * d p)) ≤
          capFactor M_cap w D * ∏ e ∈ U, m.val e (s_ext e) := by
  intro D_e eFin sv d s_ext
  let f := Tuple.sort (fun i => t (eFin i))
  let E : Fin D_e.card → Sym2 V := fun i => (eFin (f i)).val
  have eq : s_ext ∘ E = sv := by
    funext i
    exact dite_eq_left (eFin (f i)).2
  have so : Sorted D.spanningCoe s_ext E := by
    refine ⟨Subtype.val_injective.comp (eFin.injective.comp f.injective),?_,?_⟩
    · intro e
      rw [Subgraph.edgeSet_spanningCoe,← Set.Finite.mem_toFinset (Set.toFinite D.edgeSet)]
      constructor
      · intro he
        obtain ⟨i,hi⟩ := (eFin.surjective.comp f.surjective) (⟨e,he⟩ : D_e)
        exact ⟨i,congrArg Subtype.val hi⟩
      rintro ⟨i,rfl⟩
      exact (eFin (f i)).2
    rw [eq]
    exact Tuple.monotone_sort _
  have a := law s_ext E so
  rw [eq] at a
  rw [cap_spanning D w hw hm] at a
  exact a _ (shortest_words R _ d)


end
end CoulombR12.Lag
