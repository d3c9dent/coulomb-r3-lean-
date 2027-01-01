import CoulombR12.PieceDetails.Recover

/-! The exact product identity for a stamped tree. Every piece is acyclic and has unit cycle cap. -/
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

theorem size_sum (h : Decomp X L) :
    (L.map fun J => edgeCount J.1).sum = edgeCount X.1 := by
  have z := h.2.count (fun _ => 1)
  simp only [List.map_map,Function.comp_def,Finset.sum_const,smul_eq_mul,mul_one,
    edgeList,←edgeCount_eq_card_edgeFinset] at z
  exact z.symm

theorem product (h : Decomp X L) (wl : Sym2 V → Fin m → ℝ) :
    (L.map fun J => edgeWeightProd wl J.1).prod = edgeWeightProd wl X.1 := by
  let f := fun e => match X.1.stamp e with
    | none => (1:ℝ)
    | some l => wl e l
  change _ = ∏ e ∈ edgeList X, f e
  rw [h.2.weight f,List.map_map]
  apply congrArg List.prod
  refine List.map_congr_left fun J hJ => ?_
  change edgeWeightProd wl J.1 = ∏ e ∈ edgeList J, f e
  apply Finset.prod_congr rfl
  intro e he
  have s := (J.1.stamp_support e).mpr (CoulombR3.Section2.mem_edgeFinset.mp he)
  unfold f
  rw [(h.1 J hJ).2 e s]
  cases J.1.stamp e <;> rfl

lemma exp_sum {ι : Type*} (L : List ι) (f : ι → ℝ) :
    (L.map fun i => Real.exp (-f i)).prod = Real.exp (-(L.map f).sum) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons,List.prod_cons,ih,neg_add,Real.exp_add]

theorem price (h : Decomp X L) (tree : X.1.sub.coe.IsAcyclic)
    {M : ℝ} (hm : 0 < M) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (wl : Sym2 V → Fin m → ℝ) (c B u : ℝ) :
    (L.map (weightP M c B u w wl)).prod =
      Real.exp (-(L.map fun J => penaltyS c B u J.1).sum) * edgeWeightProd wl X.1 := by
  have h₁ : L.map (weightP M c B u w wl) =
      L.map fun J => Real.exp (-penaltyS c B u J.1) * edgeWeightProd wl J.1 := by
    apply List.map_congr_left
    intro J hJ
    have hj := acyclic_sub29 (h.1 J hJ).1 tree
    rw [weightP,capFactor_eq_one_of_isAcyclic hm w _ hj (fun e _ => hw e),mul_one]
  rw [h₁,List.prod_map_mul,exp_sum,product h wl]

end
end CoulombR12.PieceDetails
