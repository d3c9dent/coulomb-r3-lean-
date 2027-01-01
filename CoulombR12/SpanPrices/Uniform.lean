import CoulombR12.SpanPrices.Scale

/-! Uniform smallness of the ordinary displacement, clamped speed tolerance and first-moment endpoint error relative to b_circ. -/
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

/-- A power saving in the angle is uniform over M and Q. The logarithm
has not been suppressed in the input bound. -/
theorem ordinary_error (C ι τ ε : ℝ) (cp : 0 < C) (s : τ < 2*ι) (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ M Q : ℝ, 0 < Q →
      N^(-(1/2:ℝ))*N^(M/2)/Q ≤ Real.sqrt (C*Real.log N)*N^(-2*ι) →
      price N M τ ≤ ε*Q := by
  filter_upwards [eventually_log_lt_power (show 0 < 2*(2*ι-τ) by linarith)
    (show 0 < C/ε^2 by positivity),eventually_gt_atTop (1:ℝ)] with N k bg M Q qp ang
  have np := zero_lt_one.trans bg
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at k
  apply (div_le_iff₀ qp).mp
  apply (small (τ:=τ) np ang).trans
  rw [show -2*ι+τ = -(2*ι-τ) by ring, Real.rpow_neg np.le, ←div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,k.le.trans_eq ?_⟩
  rw [mul_pow,←Real.rpow_mul_natCast np.le]
  push_cast
  ring_nf

lemma speed_safe (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ q : ℝ, N^(-(1/3:ℝ)) ≤ q →
      fixedP N μ₁ ≤ ε*q := by
  filter_upwards [Route.constants (1/ε) (by positivity)
    (show -(1/2:ℝ)+24*μ₁ < -(1/3:ℝ) by
      linarith [CyclePowers.positive,CyclePowers.tiny])] with N h q low
  rw [div_mul_eq_mul_div,div_le_iff₀ ep,one_mul,mul_comm _ ε] at h
  exact h.trans (mul_le_mul_of_nonneg_left low ep.le)

lemma endpoint (C ε : ℝ) (cp : 0 < C) (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ q : ℝ, N^(-32*μ₁) ≤ 4*q →
      C*Real.log N/(N*q^2) ≤ ε*floor N μ₁ := by
  filter_upwards [eventually_log_lt_power
    (show 0 < 1/2-65*μ₁ by linarith [CyclePowers.positive,CyclePowers.tiny])
    (show 0 < 16*C/ε by positivity),eventually_gt_atTop (1:ℝ)] with N k bg q low
  have np := zero_lt_one.trans bg
  have qp : 0 < q := by linarith only [low,Real.rpow_pos_of_pos np (-32*μ₁)]
  have f := base np μ₁
  have l : N^((1/2:ℝ)-65*μ₁) = floor N μ₁ * N * (N^(-32*μ₁))^2 := by
    rw [floor,Marks.raw,←Real.rpow_mul_natCast np.le,←Real.rpow_add_one np.ne',
      ←Real.rpow_add np]
    congr 1
    push_cast
    ring
  rw [div_mul_eq_mul_div,div_lt_iff₀ ep,l] at k
  rw [div_le_iff₀ (by positivity)]
  have h := pow_le_pow_left₀ (Real.rpow_nonneg np.le _) low 2
  linarith only [k,mul_le_mul_of_nonneg_left h (show 0 ≤ ε*floor N μ₁*N by positivity)]

end
end CoulombR12.SpanPrices
