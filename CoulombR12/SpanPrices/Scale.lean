import CoulombR12.CyclePowers.Height

/-! The printed phase and lower-radius scales, one-chord density and tree factor. No speed or weight parameter is fixed before the sample size. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SpanPrices
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages
open UnmarkedTable (fixedP)
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Initial (ud)
variable {N M C K Q p q x y b μ δ α τ ι ψ L w H A S D E κ : ℝ}

/-- The lower threshold b_circ for a chord other than h. -/
def floor (N μ : ℝ) := Marks.raw N (-μ)

/-- The phase tolerance of the ordinary comparison in cases one and two. -/
def price (N M τ : ℝ) := Marks.raw N (M/2+τ)

/-- Fixed-time charge of the normalized chord with density enlarged in position. -/
def chord (N α p x : ℝ) := N^(-1+4*α) * (max p x/p)^3

lemma positive (np : 0 < N) (M τ : ℝ) : 0 < price N M τ := by
  unfold price Marks.raw
  positivity

lemma base (np : 0 < N) (μ : ℝ) : 0 < floor N μ := by
  unfold floor Marks.raw
  positivity

lemma err0 (np : 0 < N) :
    price N M τ = N^(-(1/2:ℝ))*N^(M/2+τ) ∧
    floor N μ = N^(-(1/2:ℝ))*N^(-μ) := by
  simp only [price,floor,Marks.raw,Real.rpow_add np,and_self]

lemma small (np : 0 < N)
    (deflect : N^(-(1/2:ℝ))*N^(M/2)/Q ≤ C*N^(-2*ι)) :
    price N M τ/Q ≤ C*N^(-2*ι+τ) := by
  rw [(err0 (μ:=0) np).1,Real.rpow_add np (M/2),Real.rpow_add np (-2*ι)]
  rw [←mul_assoc,←div_mul_eq_mul_div,←mul_assoc]
  exact mul_le_mul_of_nonneg_right deflect (by positivity)

lemma ratio (n₁ : 1 ≤ N) (up : floor N μ ≤ p) (g : 0 ≤ x+μ) :
    max p (Marks.raw N x) / p ≤ N^(x+μ) := by
  have np := zero_lt_one.trans_le n₁
  have pp := (base np μ).trans_le up
  rw [div_le_iff₀ pp,max_le_iff]
  refine ⟨le_mul_of_one_le_left pp.le (Real.one_le_rpow n₁ g),?_⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left up
    (show 0 ≤ N^(x+μ) by positivity))
  unfold floor Marks.raw
  rw [←Real.rpow_add np]
  congr 1
  ring

lemma enlargement (n₁ : 1 ≤ N) (up : floor N μ ≤ p) (g : 0 ≤ x+μ) :
    chord N α p (Marks.raw N x) ≤ N^(-1+4*α+3*(x+μ)) := by
  have np := zero_lt_one.trans_le n₁
  have pp := (base np μ).trans_le up
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold Marks.raw;positivity) (ratio n₁ up g) 3)
    (show 0 ≤ N^(-1+4*α) by positivity)).trans_eq ?_
  rw [←Real.rpow_mul_natCast np.le,←Real.rpow_add np]
  congr 1
  push_cast
  ring

theorem chordone (n₁ : 1 ≤ N) (up : floor N μ ≤ p) (mn : 0 ≤ μ)
    (wt : N^M ≤ w) :
    chord N α p (Marks.raw N (3*μ)) ≤ N^(-1+12*μ+4*α) ∧
    N^δ / w ≤ N^(-M+δ) := by
  have np := zero_lt_one.trans_le n₁
  constructor
  · exact (enlargement n₁ up (show 0 ≤ 3*μ+μ by positivity)).trans_eq
      (by congr 1;ring)
  · refine (div_le_div_of_nonneg_left (by positivity) (by positivity) wt).trans_eq ?_
    rw [←Real.rpow_sub np]
    congr 1
    ring

theorem preCost (n₁ : 1 ≤ N) (up : floor N μ ≤ p) (mn : 0 ≤ μ)
    (wt : N^M ≤ w) :
    chord N α p (fixedP N μ)* (N^δ/w) ≤ N^(-1-M+δ+4*α+75*μ) := by
  have np := zero_lt_one.trans_le n₁
  have wp := (Real.rpow_pos_of_pos np M).trans_le wt
  refine (mul_le_mul (enlargement (α:=α) n₁ up (show 0 ≤ 24*μ+μ by positivity))
    (chordone (δ:=δ) (α:=α) n₁ up mn wt).2 (by positivity) (by positivity)).trans_eq ?_
  rw [←Real.rpow_add np]
  congr 1
  ring

end
end CoulombR12.SpanPrices
