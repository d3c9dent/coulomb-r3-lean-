import CoulombR12.PieceDetails.Small

/-! Project the entire family back to unstamped trees, summing all stamps on every edge. -/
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

variable [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "Graph" => ConnStampedSubgraph G (Fin m)

/-- Sum over the actual edge stamps before forgetting the labels.
The injection follows Section2.arm_fiber29. -/
theorem unstamped (w : Sym2 V → ℝ) (wl : Sym2 V → Fin m → ℝ)
    (hp : ∀ e l, 0 ≤ wl e l) (hs : ∀ e, ∑ l, wl e l = w e)
    (D : G.Subgraph) (hD_conn : D.Connected) :
    ∏ e ∈ (Set.toFinite D.edgeSet).toFinset, w e ≤
      ∑ X : Graph with X.1.sub = D, edgeWeightProd wl X.1 := by
  let ED : Finset (Sym2 V) := (Set.toFinite D.edgeSet).toFinset
  let mkSt : (ED → Fin m) → ConnStampedSubgraph G (Fin m) := fun σ =>
    ⟨{ sub := D
       stamp := fun e => if h : e ∈ ED then some (σ ⟨e, h⟩) else none
       stamp_support := fun e => by
         by_cases h : e ∈ ED
         · simp only [h, ↓reduceDIte, ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
           exact (Set.Finite.mem_toFinset _).mp h
         · simp only [h, ↓reduceDIte, ne_eq, not_true_eq_false, false_iff]
           exact fun hm => h ((Set.Finite.mem_toFinset _).mpr hm) },
     hD_conn⟩
  have hmk_inj : Function.Injective mkSt := by
    intro σ₁ σ₂ hEq
    funext ⟨e, he⟩
    have hst := congrArg (fun H : ConnStampedSubgraph G (Fin m) => H.1.stamp e) hEq
    simp only [mkSt, he, ↓reduceDIte, Option.some.injEq] at hst
    exact hst

  let W : Graph → ℝ := fun X => edgeWeightProd wl X.1
  have hi : ∑ σ, W (mkSt σ) ≤ ∑ X : Graph with X.1.sub = D, W X := by
    rw [← Finset.sum_image (f:=W) (g:=mkSt) (fun _ _ _ _ h => hmk_inj h)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro X hx
      obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · exact fun X _ _ => edgeWeightProd_nonneg wl hp _
  refine le_trans ?_ hi
  rw [← sum_stampings_edgeWeightProd w wl hs D]
  refine le_of_eq (Finset.sum_congr rfl fun σ _ => ?_)
  symm
  have prod : edgeWeightProd wl (mkSt σ).1 = ∏ e : ED, wl e.1 (σ e) := by
    unfold edgeWeightProd
    change (∏ e ∈ ED, _) = _
    rw [← Finset.prod_coe_sort ED]
    apply Finset.prod_congr rfl
    intro e _
    simp [mkSt,e.2]
  exact prod

theorem family (w : Sym2 V → ℝ) (wl : Sym2 V → Fin m → ℝ)
    (hp : ∀ e l, 0 ≤ wl e l) (hs : ∀ e, ∑ l, wl e l = w e)
    (s : Finset G.Subgraph) (hc : ∀ D ∈ s, D.Connected) :
    (∑ D ∈ s, ∏ e ∈ (Set.toFinite D.edgeSet).toFinset, w e) ≤
      ∑ X : Graph with X.1.sub ∈ s, edgeWeightProd wl X.1 := by
  refine (Finset.sum_le_sum fun D hD => unstamped w wl hp hs D (hc D hD)).trans ?_
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply le_of_eq
  exact Finset.sum_congr rfl fun X _ => by simp

end
end CoulombR12.PieceDetails
