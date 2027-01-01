import CoulombR12.SpanPrices.Uniform
import CoulombR12.PhysicalClamp.Accuracy
import CoulombR12.ClampedField.Logarithm

/-! Uniform first-moment error o(b_circ). The logarithm is bounded using the actual N, p, q and the weak-angle inequality. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.AdjacentChange
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open ClampedField
open Returns (Threshold)
open scoped Interval
variable {N C ε M H T c q p u σ t l r v a K : ℝ} {R : Scale}
    {n : ℕ} {P : GroupSystem n} {e : LocalEdge P} {B : VlasovBackground}
    {f : Profile P e.left e.right} {cal : Calibration B}

lemma range (n₂ : 2 ≤ R.n) (small : 1/(R.n*R.p*R.q^2) ≤ 1)
    (one : R.q ≤ 1) (d : 0 ≤ t) (u : t ≤ 1) :
    1+R.q*t/R.p ≤ R.n^(2:ℝ) := by
  have np := R.hn
  have qp := R.hq
  have pp := R.hp
  have h : 1 ≤ R.n*R.p := by
    rw [div_le_iff₀ (by positivity),one_mul] at small
    exact small.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ qp.le one))
  have l : R.q*t/R.p ≤ R.n := (div_le_iff₀ pp).mpr
    (((mul_le_of_le_one_left d one).trans u).trans h)
  rw [Real.rpow_two]
  nlinarith only [l,n₂]

theorem moment (c ε : ℝ) (cp : 0 < c) (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ R : Scale, R.n = N → R.c = c → R.q ≤ 1 →
      N^(-32*μ₁) ≤ 4*R.q → 1/(R.n*R.p*R.q^2) ≤ 8*N^(-2*ι₀) →
      ∀ t ∈ Icc (0:ℝ) 1, R.moment t ≤ ε * SpanPrices.floor N μ₁ := by
  filter_upwards [SpanPrices.endpoint (4/c^2*2) ε (by positivity) ep,
    Route.constants 8 (by norm_num) (show -2*ι₀ < 0 by linarith [CyclePowers.angles]),
    eventually_ge_atTop (2:ℝ)] with N price z n₂ R rn rc s low h t k
  rw [Real.rpow_zero] at z
  have m := R.moment_log k.1 (range (by rwa [rn]) (h.trans z) s k.1 k.2)
  rw [rn,rc] at m
  exact m.trans (price R.q low)

lemma angle_for_bin {C₇ : ℝ} (m : CoreEstimate.Match cal f) (rn : R.n = P.N)
    (v : RetainedForce.Bin f C₇ R.c R.p R.q) (h : angle e ≤ P.N^(-2*ι₀))
    (floor : P.N^(-32*μ₁) ≤ 2*e.initialScale) :
    R.q ≤ 1 ∧ P.N^(-32*μ₁) ≤ 4*R.q ∧
      1/(R.n*R.p*R.q^2) ≤ 8*P.N^(-2*ι₀) := by
  rw [←m.speed] at floor
  refine ⟨v.qu.trans f.hQ1,by linarith only [floor,v.ql],?_⟩
  rw [neg_mul]
  exact PhysicalClamp.small R rn v (CyclePowers.angle_of m h)

end
end CoulombR12.AdjacentChange
