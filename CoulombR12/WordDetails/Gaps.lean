import CoulombR12.WordDetails.Minimum

/-! Kept gap product on the union of the two cyclic edge sets for the rescaled time horizon. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WordDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open Repeat Sync Coordinates Passages
variable {n m J R : ℕ} {V : Type} [Fintype V] {G : SimpleGraph V}
    {B : VlasovBackground} {P Q : GroupSystem n} {N A C a b T : ℝ} {r q : ℝ → ℝ}

open Repetition
omit [Fintype V] in
lemma union_charge (D U W : Finset (Sym2 V)) (l : U ⊆ D) (r : W ⊆ D)
    (a b : Multiplier V) (t : D → ℝ) :
    let ts := fun e => if h : e ∈ D then t ⟨e,h⟩ else 0
    (∏ e : D, Real.sqrt (scale U a e.val (t e) * scale W b e.val (t e))) =
      ∏ e ∈ U ∪ W, Real.sqrt (scale U a e (ts e) * scale W b e (ts e)) := by
  intro ts
  rw [Finset.prod_subset (Finset.union_subset l r) (by
    intro e _ h
    have h' := not_or.mp (mt Finset.mem_union.mpr h)
    simp [scale,h'.1,h'.2])]
  rw [←Finset.prod_coe_sort D]
  exact Finset.prod_congr rfl fun e _ => by simp [ts,e.2]

theorem gaps
    (D : G.Subgraph) (R : ℕ) {M_cap s T : ℝ} (hM : 1 ≤ M_cap) (hs0 : 0 ≤ s) (hsT : s ≤ T) (short : T ≤ 1)
    (w w_tilde : Sym2 V → ℝ)
    (hw : ∀ e ∈ D.edgeSet, 0 ≤ w e) (hwt : ∀ e ∈ D.edgeSet, 0 ≤ w_tilde e)
    (U U_tilde : Finset (Sym2 V))
    (hU_sub : U ⊆ (Set.toFinite D.edgeSet).toFinset)
    (hUt_sub : U_tilde ⊆ (Set.toFinite D.edgeSet).toFinset)
    (a b : Multiplier V)
    (t : (Set.toFinite D.edgeSet).toFinset → ℝ)
    (ht : ∀ e, t e ∈ Set.Icc 0 s)
    (hrx1 : let D_e := (Set.toFinite D.edgeSet).toFinset
      let eFin : Fin D_e.card ≃ D_e := (Fintype.equivFinOfCardEq (Fintype.card_coe D_e)).symm
      let sv : Fin D_e.card → ℝ := (fun i => t (eFin i)) ∘ Tuple.sort (fun i => t (eFin i))
      let d : Fin (D_e.card - 1) → ℝ := fun p => sv ⟨p.val + 1, by omega⟩ - sv ⟨p.val, by omega⟩
      let s_ext : Sym2 V → ℝ := fun e => if h : e ∈ D_e then t ⟨e, h⟩ else 0
      (∏ p ∈ shortestGapSet R (D_e.card - 1) d, min 1 (M_cap * d p)) ≤
          capFactor M_cap w D * ∏ e ∈ U, (a.val e (s_ext e)))
    (hrx2 : let D_e := (Set.toFinite D.edgeSet).toFinset
      let eFin : Fin D_e.card ≃ D_e := (Fintype.equivFinOfCardEq (Fintype.card_coe D_e)).symm
      let sv : Fin D_e.card → ℝ := (fun i => t (eFin i)) ∘ Tuple.sort (fun i => t (eFin i))
      let d : Fin (D_e.card - 1) → ℝ := fun p => sv ⟨p.val + 1, by omega⟩ - sv ⟨p.val, by omega⟩
      let s_ext : Sym2 V → ℝ := fun e => if h : e ∈ D_e then t ⟨e, h⟩ else 0
      (∏ p ∈ shortestGapSet R (D_e.card - 1) d, min 1 (M_cap * d p)) ≤
          capFactor M_cap w_tilde D * ∏ e ∈ U_tilde, (b.val e (s_ext e))) :
    let ts := fun e => if h : e ∈ (Set.toFinite D.edgeSet).toFinset then t ⟨e,h⟩ else 0
    sortedKeptGapProd (Set.toFinite D.edgeSet).toFinset t ≤
      walkLn R (Set.toFinite D.edgeSet).toFinset.card T *
        Real.sqrt (capFactor M_cap w D * capFactor M_cap w_tilde D) *
        ∏ e ∈ U ∪ U_tilde, Real.sqrt (scale U a e (ts e) * scale U_tilde b e (ts e)) := by
  have z := lag_product D R hM hs0 hsT w w_tilde hw hwt U U_tilde hU_sub hUt_sub a b t ht hrx1 hrx2
  rw [max_eq_left short,one_pow,one_mul,union_charge _ _ _ hU_sub hUt_sub] at z
  exact z

end
end CoulombR12.WordDetails
