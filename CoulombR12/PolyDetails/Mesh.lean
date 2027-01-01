import CoulombR12.PolyDetails.Interval

/-! The exact stopping test, floor on the mesh and logarithmic depth. All allow a singleton root. -/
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

def width (X : TestGroup k) (m : ℕ) := X.t₁ / (2:ℝ)^m
def value (X : TestGroup k) (m j : ℕ) :=
  scaleB X.toGroupSystem (dyadicLeft X.t₁ m j) (dyadicRight X.t₁ m j)

def terminal (X : TestGroup k) (δ C : ℝ) (m j : ℕ) :=
  width X m ≤ δ ∧ width X m ^ 2 * value X m j ≤ C

def mesh (X : TestGroup k) (m : ℕ) := max (width X m) X.N⁻¹

def ceiling (X : TestGroup k) := ⌈Real.logb 2 X.N⌉₊

theorem horizon (X : TestGroup k) : 0 ≤ X.t₁ := by simpa only [X.ht₀] using X.ht

theorem width_nn (X : TestGroup k) (m : ℕ) : 0 ≤ width X m :=
  div_nonneg (horizon X) (by positivity)

theorem width_child (X : TestGroup k) (m : ℕ) : width X (m+1) = width X m/2 := by
  unfold width
  rw [pow_succ]
  field_simp

theorem mesh_bounds (X : TestGroup k) (m : ℕ) :
    0 < mesh X (m+1) ∧ mesh X (m+1) ≤ mesh X m ∧ mesh X m ≤ 2*mesh X (m+1) := by
  have hn := inv_pos.mpr X.hN
  have w := width_nn X m
  unfold mesh
  rw [width_child]
  have x := le_max_left (width X m/2) X.N⁻¹
  have y := le_max_right (width X m/2) X.N⁻¹
  exact ⟨hn.trans_le y, max_le_max (by linarith) le_rfl,max_le (by linarith) (by linarith)⟩

theorem dyad_sub (X : TestGroup k) (hj : j < 2^m) :
    Icc (dyadicLeft X.t₁ m j) (dyadicRight X.t₁ m j) ⊆ X.J := by
  change _ ⊆ Icc X.t₀ X.t₁
  rw [X.ht₀]
  exact Icc_subset_Icc (dyadicLeft_nonneg (horizon X) _ _) (dyadicRight_le_of_lt (horizon X) hj)

theorem value_pos (X : TestGroup k) (hj : j < 2^m) : 0 < value X m j :=
  (add_pos_of_pos_of_nonneg zero_lt_one X.hL₀).trans_le
    (scale_eq (dyad_sub X hj) (dyadicLeft_le_right (horizon X) _ _)).2.1

theorem depth_log (X : TestGroup k) :
    (ceiling X:ℝ) ≤ (1 / Real.log 2 + 1)*Real.log X.N := by
  simpa [ceiling,dyadicDepth] using dyadicDepth_le_log_bound X.hN3 (show (0:ℝ) ≤ 0 from le_rfl)

theorem deepest (X : TestGroup k) (h : ceiling X ≤ m) : width X m ≤ X.N⁻¹ := by
  have n : X.N ≤ (2:ℝ)^m :=
    (le_pow_two_of_logb X.hN).trans (pow_le_pow_right₀ (by norm_num) h)
  rw [width,←one_div]
  exact (div_le_div_of_nonneg_right X.s_le_one (by positivity)).trans (one_div_le_one_div_of_le X.hN n)

end
end CoulombR12.PolyDetails
