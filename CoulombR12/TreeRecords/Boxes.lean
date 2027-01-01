import CoulombR12.TreeRecords.Fits

/-! Counting the position and corrected velocity cells in arbitrary rectangular neighborhoods. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.TreeRecords
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}
open PolyDetails
variable {i : Fin k} {g : ℝ}
open LeafDetails
variable {B : VlasovBackground} {N : ℝ} {f : Fin k → ℕ}
variable {α : Type u} {U : Type} {V : Type} {P₀ P₁ : α → Prop} {r : α → U} {w : α → V}

def count (k : ℕ) (x y : ℝ) := (2*x+3)^(3*k) * (2*y+3)^(3*k)

theorem boxes (M : TestGroup k → Prop) (t : ℝ) (x y : Fin k → R3)
    (ap : 0 < a) (bp : 0 < b) (cp : 0 ≤ C) (dp : 0 ≤ D)
    (bound : ∀ X, M X → ∀ i, ‖X.x i t-x i‖ ≤ C*(a*b) ∧ ‖X.u i t-y i‖ ≤ D*b) :
    Fits M (fun X => record X a b t) (count k C D) := by
  have cap {w v : ℝ} (p : 0 < w) (q : 0 ≤ v) :
      (((⌊2 * (v*w) / w⌋₊ + 3) ^ Fintype.card (Fin k × Fin 3) : ℕ) : ℝ) ≤
        (2*v+3)^(3*k) := by
    rw [show 2*(v*w)/w = 2*v by field_simp,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_fin,mul_comm k]
    push_cast
    gcongr
    exact Nat.floor_le (by positivity)
  let U := posCover (a*b) (C*(a*b)) (by positivity) (by positivity) x
  let V := velCover b (D*b) bp (by positivity) y
  refine ⟨U ×ˢ V,?_,fun X h => Finset.mem_product.mpr
    ⟨posCover_mem _ _ x _ (fun i => (bound X h i).1),velCover_mem _ _ y _ (fun i => (bound X h i).2)⟩⟩
  rw [Finset.card_product,Nat.cast_mul]
  exact mul_le_mul
    ((Nat.cast_le.mpr (posCover_card_le _ _ x)).trans (cap (mul_pos ap bp) cp))
    ((Nat.cast_le.mpr (velCover_card_le _ _ y)).trans (cap bp dp)) (by positivity) (by positivity)

theorem series {M : TestGroup k → Prop} (ap : 0 < a) (bp : 0 < b) (cp : 0 ≤ C)
    (bound : ∀ X, M X → ∀ Y, M Y → ∀ i,
      ‖X.x i t-Y.x i t‖ ≤ C*(a*b) ∧ ‖X.u i t-Y.u i t‖ ≤ C*b) :
    Fits M (fun X => record X a b t) ((2*C+3)^(6*k)) := by
  by_cases e : ∃ Y, M Y
  · obtain ⟨Y,h⟩ := e
    have d := boxes M t (fun i => Y.x i t) (fun i => Y.u i t)
      ap bp cp cp (fun X x => bound X x Y h)
    exact d.le (by unfold count; rw [←pow_add,show 3*k+3*k = 6*k by omega])
  · exact vacant (by positivity) e

end
end CoulombR12.TreeRecords
