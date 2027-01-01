import CoulombR12.AdjacentChange.Moment
import CoulombR12.ClampedFlight.Endpoint

/-! Uniform o(b_circ) for both comparison flights after the effective velocity change, including a negative observation time. -/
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

theorem accurate_endpoint (c L ε : ℝ) (cp : 0 < c) (ln : 0 ≤ L) (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ R : Scale, R.n = N → R.c = c → R.q ≤ 1 →
      N^(-32*μ₁) ≤ 4*R.q → 1/(R.n*R.p*R.q^2) ≤ 8*N^(-2*ι₀) →
      ∀ {H σ t : ℝ} (d : 0 ≤ H) (_ : H ≤ 1) (_ : σ ∈ Icc 0 H) (_ : t ∈ Icc (-1) H)
        (h : R.small ≤ 1/4) (y w : R3) (field : ℝ → R3 → R3) (force : ℝ → R3)
        (Z : RoughLeg (uIcc σ t) field force) (Y : RoughLeg (uIcc σ t) field 0),
        (∀ r ∈ uIcc σ t, ∀ x y, ‖field r x - field r y‖ ≤ L * ‖x - y‖) →
        (force = (fun r => R.B d y h σ r w) ∨ force = (fun r => -R.B d y h σ r w)) →
        Z.x σ = Y.x σ → Z.v σ + (∫ r in σ..t, force r) = Y.v σ →
        (∀ r ∈ uIcc σ t, ‖Z.x r - Y.x r‖ ≤ ε * SpanPrices.floor N μ₁) ∧
        ‖Z.x t-Y.x t‖ + ‖Z.v t-Y.v t‖ ≤ ε * SpanPrices.floor N μ₁ := by
  let G := Real.exp (2*(1+L))
  have gp : 0 < G := Real.exp_pos _
  filter_upwards [moment c (ε/(2*G)) cp (by positivity),eventually_gt_atTop (0:ℝ)]
    with N k np R rn rc ru ql ang H σ t d Hu hs ht h y w field force Z Y lip branch origin offset
  have g := k R rn rc ru ql ang
  have a₁ := g σ ⟨hs.1,hs.2.trans Hu⟩
  have a₂ := g (H-σ) ⟨sub_nonneg.mpr hs.2,(sub_le_self _ hs.1).trans Hu⟩
  have s : |t-σ| ≤ 2 := abs_le.mpr (by constructor <;> linarith [ht.1,ht.2,hs.1,hs.2])
  have ge : Real.exp (|t-σ| *(1+L)) ≤ G :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right s (by positivity))
  have total : (R.moment σ + R.moment (H-σ))*Real.exp (|t-σ| *(1+L)) ≤
      ε*SpanPrices.floor N μ₁ := by
    refine (mul_le_mul (add_le_add a₁ a₂) ge (by positivity)
      (by positivity [SpanPrices.base np μ₁])).trans_eq ?_
    field_simp
    ring
  have l := ClampedFlight.endpoint hs ht.2 ln Z Y lip branch origin offset
  exact ⟨fun r hr => (l.1 r hr).trans total,l.2.trans total⟩

end
end CoulombR12.AdjacentChange
