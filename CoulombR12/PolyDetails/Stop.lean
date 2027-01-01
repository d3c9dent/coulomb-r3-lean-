import CoulombR12.PolyDetails.Mesh

/-! Short intervals stop. The leaf estimate uses the maximum of the actual length and N⁻¹. Terminality passes to children. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.PolyDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}

theorem floor_bound (hn : value X m j ≤ C*X.N^2) :
    (X.N⁻¹)^2 * value X m j ≤ C := by
  have p := X.hN
  calc
    _ ≤ (X.N⁻¹)^2 * (C*X.N^2) := mul_le_mul_of_nonneg_left hn (sq_nonneg _)
    _ = _ := by field_simp

theorem short (low : X.N⁻¹ ≤ δ) (hj : j < 2^m)
    (hn : value X m j ≤ C*X.N^2) (h : width X m ≤ X.N⁻¹) :
    terminal X δ C m j := by
  refine ⟨h.trans low, le_trans ?_ (floor_bound hn)⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (width_nn X m) h _) (value_pos X hj).le

theorem leaf (low : X.N⁻¹ ≤ δ) (hn : value X m j ≤ C*X.N^2)
    (good : terminal X δ C m j) :
    mesh X m ≤ δ ∧ (mesh X m)^2 * value X m j ≤ C := by
  refine ⟨max_le good.1 low,?_⟩
  unfold mesh
  rcases le_total (width X m) X.N⁻¹ with h | h
  · rw [max_eq_right h]
    exact floor_bound hn
  · rw [max_eq_left h]
    exact good.2

theorem parent_index (h : j < 2^(m+1)) : j/2 < 2^m := by
  rw [pow_succ] at h
  omega

theorem child (hj : j < 2^(m+1)) (p : terminal X δ C m (j/2)) :
    terminal X δ C (m+1) j := by
  have w : width X (m+1) ≤ width X m := by rw [width_child]; exact half_le_self (width_nn X m)
  have h := dyadInterval_subset_parent (horizon X) (Nat.succ_pos m) hj
  have v : value X (m+1) j ≤ value X m (j/2) := scale_mono
    (dyadicLeft_le_right (horizon X) _ _) h (dyad_sub X (parent_index hj))
  exact ⟨w.trans p.1, (mul_le_mul (pow_le_pow_left₀ (width_nn X (m+1)) w _) v
    (value_pos X hj).le (sq_nonneg _)).trans p.2⟩

end
end CoulombR12.PolyDetails
