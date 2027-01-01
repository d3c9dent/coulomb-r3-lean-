import CoulombR12.SpanPrices.Scale

/-! One Hilbert–Schmidt factor pays the square root of the cubic enlargement. The gains include all subcases of the large-span argument. -/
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

lemma enlargement_ratio (np : 0 < N) :
    Marks.raw N (M/2) / floor N μ = N^(M/2+μ) := by
  rw [Marks.raw,floor,Marks.raw,←Real.rpow_sub np]
  congr 1
  ring

lemma hs (n₁ : 1 ≤ N) (mn : 0 ≤ μ) (m : 0 ≤ M) (cn : 0 ≤ C)
    (kn : 0 ≤ K) (size : K ≤ C*Marks.raw N (M/2)) :
    Real.sqrt ((1+K/floor N μ)^3) ≤ Real.sqrt ((1+C)^3) * N^(3*M/4+3*μ/2) := by
  have np := zero_lt_one.trans_le n₁
  have bn := base np μ
  have upper : 1+K/floor N μ ≤ (1+C)*N^(M/2+μ) := by
    rw [add_mul,one_mul]
    refine add_le_add (Real.one_le_rpow n₁ (by positivity)) ?_
    exact (div_le_div_of_nonneg_right size bn.le).trans_eq
      (by rw [mul_div_assoc,enlargement_ratio np])
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(pow_le_pow_left₀ (by positivity) upper 3).trans_eq ?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    ←Real.rpow_mul_natCast np.le,←Real.rpow_mul_natCast np.le]
  congr 2
  push_cast
  ring

theorem off_cycle (n₁ : 1 ≤ N) (mn : 0 ≤ μ) (m : 0 ≤ M) (cn : 0 ≤ C)
    (kn : 0 ≤ K) (size : K ≤ C*Marks.raw N (M/2)) (up : floor N μ ≤ p)
    (wt : N^M ≤ w) :
    chord N α p (fixedP N μ) * (N^δ/w) * Real.sqrt ((1+K/floor N μ)^3) ≤
      Real.sqrt ((1+C)^3) * N^(-1-M/4+δ+4*α+77*μ) := by
  have np := zero_lt_one.trans_le n₁
  refine (mul_le_mul (preCost (δ:=δ) (α:=α) n₁ up mn wt)
    (hs n₁ mn m cn kn size) (by positivity) (by positivity)).trans ?_
  rw [mul_left_comm,←Real.rpow_add np]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n₁
    (by linarith)) (Real.sqrt_nonneg _)

/-- All seven exponents retain at least one full μ₁ past the
allowances L (including the bounded-tree costs and logarithms). -/
theorem gains (hm : μ₀/2 ≤ M) (spare : δ+4*α+3*τ+L ≤ μ₁/100)
    (tn : 0 ≤ τ) :
    -1+δ+4*α+14*μ₁+3*τ-M+L < -1-μ₁ ∧
    -1+δ+4*α+14*μ₁+3*τ-2*ι₀+L < -1-μ₁ ∧
    -1+δ+4*α+2*τ-M+L < -1-μ₁ ∧
    -1+δ+4*α+2*τ-1/6-M/2+L < -1-μ₁ ∧
    -1+δ+4*α+2*τ-16*μ₁+L < -1-μ₁ ∧
    -1-M+δ+4*α+75*μ₁+L < -1-μ₁ ∧
    -1-M/4+δ+4*α+77*μ₁+L < -1-μ₁ := by
  have g : 10000*μ₁ ≤ ι₀ := by norm_num [ι₀,μ₁,μ₀,Tree.d₀,Fan.η]
  have q := CyclePowers.exponent_ratio.2
  have z := CyclePowers.positive
  repeat' constructor
  all_goals linarith

end
end CoulombR12.SpanPrices
