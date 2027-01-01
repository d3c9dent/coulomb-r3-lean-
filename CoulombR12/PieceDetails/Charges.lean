import CoulombR12.PieceDetails.Price
import CoulombR12.StampDetails.Allocation

/-! Apply the revised incidence allocation to all the pieces of the rooted list at once. -/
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
variable {X Y Z : ConnStampedSubgraph G (Fin m)} {L : List (ConnStampedSubgraph G (Fin m))}

theorem real_sum (h : Decomp X L) (f : Sym2 V → ℝ) :
    (L.map fun J => ∑ e ∈ edgeList J, f e).sum = ∑ e ∈ edgeList X, f e := by
  apply neg_injective
  apply Real.exp_injective
  rw [←exp_sum,←Finset.sum_neg_distrib,Real.exp_sum,h.2.weight (fun e => Real.exp (-f e)),
    List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro J _
  simp only [Function.comp_def,←Finset.sum_neg_distrib,Real.exp_sum]

variable {c₀ B₀ u : ℝ}

theorem distribute (X : Graph) (c₀ B₀ : ℝ) (hu : 0 < u) :
    ∃ f : Sym2 V → ℝ, (∑ e ∈ edgeList X, f e) = penaltyS c₀ B₀ u X.1 ∧
    ∀ J : Graph, J.1 ≤ X.1 → penaltyS c₀ B₀ u J.1 ≤ ∑ e ∈ edgeList J, f e := by
  obtain ⟨_,a,_,_,_,_,ht,hs⟩ := StampDetails.allocation X.1
  let f := fun e => (edgeCount X.1:ℝ)/(c₀^2*u) + u * stampVariation X.1 * a e / B₀^2
  have price (J : Graph) : (∑ e ∈ edgeList J, f e) =
      (edgeCount J.1:ℝ)*edgeCount X.1/(c₀^2*u) +
        u*stampVariation X.1*(∑ e ∈ edgeList J, a e)/B₀^2 := by
    simp only [f,Finset.sum_add_distrib,Finset.sum_const,edgeList,nsmul_eq_mul,
      ←edgeCount_eq_card_edgeFinset,←Finset.sum_div,←Finset.mul_sum]
    ring
  refine ⟨f,?_,?_⟩
  · rw [price]
    unfold edgeList
    rw [ht,penaltyS]
    ring
  · intro J hj
    rw [price,penaltyS,sq (edgeCount J.1:ℝ),sq (stampVariation J.1),mul_assoc u (stampVariation X.1)]
    have x : (edgeCount J.1:ℝ) ≤ edgeCount X.1 := by exact_mod_cast edgeCount_le_of_le hj
    have y := stampVariation_nonneg J.1
    exact add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left x (by positivity)) (by positivity))
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul (stampVariation_mono hj) (hs J.1 hj) y (stampVariation_nonneg X.1)) hu.le)
        (by positivity))

lemma list_mono {ι : Type*} {f g : ι → ℝ} (l : List ι) (h : ∀ i ∈ l, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h _ (by simp)) (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem price_sub (h : Decomp X L) (c₀ B₀ : ℝ) (hu : 0 < u) :
    (L.map fun J => penaltyS c₀ B₀ u J.1).sum ≤ penaltyS c₀ B₀ u X.1 := by
  obtain ⟨f,eq,le⟩ := distribute X c₀ B₀ hu
  rw [←eq,←real_sum h f]
  exact list_mono L (fun J hJ => le _ (h.1 J hJ))

end
end CoulombR12.PieceDetails
