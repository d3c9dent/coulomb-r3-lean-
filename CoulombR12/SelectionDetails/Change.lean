import CoulombR3.Section2.DominantBoundary

/-! Changing one stamp costs at most 404 L/B, and adding a touching edge costs zero, one or two ranks. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SelectionDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m K R n q : ℕ}
  {N δ α ε c B L : ℝ}
local notation "Graph" => ConnStampedSubgraph G (Fin m)

/-- Changing one stamp. The size term cancels exactly. -/
theorem change (hb : 1 ≤ B) (hl : 0 < L)
    (X Y : Graph) (e : Sym2 V) (h : X.1.sub = Y.1.sub)
    (hs : ∀ f, f ≠ e → X.1.stamp f = Y.1.stamp f)
    (hu : stampVariation X.1 ≤ 100*B) :
    penaltyS c B L Y.1 - penaltyS c B L X.1 ≤ (4*stampVariation X.1+4)*L/B^2 ∧
    (4*stampVariation X.1+4)*L/B^2 ≤ 404*L/B := by
  have hp : 0 < B := by linarith
  have diff := le_trans (le_abs_self _) (stampVariation_update_diff_le_two X.1 Y.1 e h hs)
  have a := pow_le_pow_left₀ (stampVariation_nonneg Y.1)
    (show stampVariation Y.1 ≤ stampVariation X.1 + 2 by linarith) 2
  have eq : edgeCount X.1 = edgeCount Y.1 := by rw [edgeCount,edgeCount,h]
  constructor
  · rw [penaltyS,penaltyS,eq,add_sub_add_left_eq_sub,← sub_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg B)
    linarith only [mul_le_mul_of_nonneg_left a hl.le]
  · apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
    rw [show 404*L/B*B^2 = 404*L*B by field_simp]
    linarith only [mul_le_mul_of_nonneg_right (show 4*stampVariation X.1+4 ≤ 404*B by linarith) hl.le]

lemma jump (F : Finset (Sym2 V)) (J : G.Subgraph) (e : Sym2 V) :
    jump29 F J e = (if ∀ x ∈ e, x ∈ J.verts then 1 else 0) + (if e ∈ F then 1 else 0) ∧
      jump29 F J e ∈ Finset.Icc 0 2 := by
  refine ⟨rfl,?_⟩
  rw [Finset.mem_Icc]
  unfold jump29
  split_ifs <;> omega

end
end CoulombR12.SelectionDetails
