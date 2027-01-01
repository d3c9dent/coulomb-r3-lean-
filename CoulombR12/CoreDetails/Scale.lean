import CoulombR12.GrowDetails.Exposures
import CoulombR12.ForestRules.Theorem

/-! Quantitative core size, with the original ceiling and both strict inequalities of Step 3. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CoreDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph Reduction Reduction.Blocks
variable {V : Type} [Fintype V] {G : SimpleGraph V} {X Y : Finset (Sym2 V)}
    {A J T : G.Subgraph} {w : Sym2 V → ℝ} {N α a b δ : ℝ} {g k m r : ℕ}
attribute [local irreducible] Sync.size

def length (b : ℝ) (r : ℕ) := ⌈4/b⌉₊+6*r

def power (a b : ℝ) (r : ℕ) := ((length b r:ℝ)-6*r)*b-6*r*a-3/2

lemma slack (hr : r < g) (ha : 0 < a)
    (hu : a < 1/10^7*((g:ℝ)+1)^(-4:ℤ)) : 6*r*a < 1/2 := by
  have h : (r:ℝ) < g := by exact_mod_cast hr
  have x := Nat.cast_nonneg (α:=ℝ) g
  rw [zpow_neg,zpow_ofNat,←div_eq_mul_inv,lt_div_iff₀ (by positivity)] at hu
  have q : (r:ℝ) ≤ ((g:ℝ)+1)^4 :=
    h.le.trans ((le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)).trans
      (le_self_pow₀ (by linarith) (by decide)))
  linarith [mul_le_mul_of_nonneg_left q ha.le]

theorem exponent (hb : 0 < b) (small : 6*r*a < 1/2) : 2 < power a b r := by
  have z := (div_le_iff₀ hb).mp (Nat.le_ceil (4/b))
  unfold power length
  push_cast
  linarith

theorem space (hr : r < g) (hb : 0 < b) (hu : b < 1) :
    2*length b r+r+1 < Sync.size g b := by
  have z := Nat.ceil_lt_add_one (show 0 ≤ 4/b by positivity)
  have t : (r:ℝ) < g := by exact_mod_cast hr
  have q : 2*(4/b+1+6*(r:ℝ))+r+1 < 10^4*((g:ℝ)+1)^2/b := by
    rw [lt_div_iff₀ hb]
    have x : 4/b*b = 4 := div_mul_cancel₀ _ hb.ne'
    nlinarith [Nat.cast_nonneg (α:=ℝ) r, mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) r) hu.le]
  have s : 2*(length b r:ℝ)+r+1 < (Sync.size g b:ℝ) := by
    unfold Sync.size
    refine lt_of_lt_of_le ?_ (Nat.le_ceil _)
    unfold length
    push_cast
    linarith
  exact_mod_cast s

end
end CoulombR12.CoreDetails
