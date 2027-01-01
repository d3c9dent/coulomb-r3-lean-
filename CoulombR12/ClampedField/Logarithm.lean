import CoulombR12.ClampedField.Asymptotic

/-! Exact rescaling by R_Q. The logarithmic moment is uniformly o(R_Q) whenever N Q³ has a power lower bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ClampedField
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped ContDiff Interval
variable {d D K L a b c t N p Q H σ : ℝ} {x y z u v : R3}

namespace Scale
variable (P : Scale)

lemma moment_scaled (t : ℝ) :
    P.moment t * Real.sqrt (P.n*P.q) =
      (4/P.c^2 * Real.log (1+P.q*t/P.p))/Real.sqrt (P.n*P.q^3) := by
  have k := P.hn
  have r := P.hq
  have s : P.n*P.q^3 = (P.n*P.q)*P.q^2 := by ring
  rw [s,Real.sqrt_mul (show 0 ≤ P.n*P.q by positivity),Real.sqrt_sq r.le]
  unfold moment major
  have m := P.hc
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

lemma moment_log (ht : 0 ≤ t) (d : 1+P.q*t/P.p ≤ P.n^D) :
    P.moment t ≤ (4/P.c^2 * D)*Real.log P.n/(P.n*P.q^2) := by
  have k := P.hn
  have r := P.hq
  have u := P.hp
  have w := P.hc
  have l := Real.log_le_log (by positivity) d
  rw [Real.log_rpow k] at l
  unfold moment major
  field_simp
  rw [add_div,div_self u.ne']
  exact l

theorem moment_rq (c D β ε : ℝ) (hb : 0 < β) (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ P : Scale, P.n = N → P.c = c → N^β ≤ N*P.q^3 →
      ∀ t ≥ 0, 1+P.q*t/P.p ≤ N^D →
        P.moment t ≤ ε * (Real.sqrt (N*P.q))⁻¹ := by
  have r := ((isLittleO_log_rpow_atTop (half_pos hb)).const_mul_left (4/c^2*D)).bound ep
  filter_upwards [r] with N k P e f a t pos b
  subst N
  have n := P.hn
  have q := P.hq
  have u := P.hp
  have w := P.hc
  have p := Real.log_le_log (by positivity) b
  rw [Real.log_rpow n] at p
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),moment_scaled,div_le_iff₀ (by positivity),f]
  have l : P.n^(β/2) ≤ Real.sqrt (P.n*P.q^3) := by
    rw [Real.sqrt_eq_rpow,div_eq_mul_one_div β,Real.rpow_mul n.le]
    exact Real.rpow_le_rpow (by positivity) a (by norm_num)
  change ‖4/c^2*D*Real.log P.n‖ ≤ ε*‖P.n^(β/2)‖ at k
  rw [Real.norm_of_nonneg (show 0 ≤ P.n^(β/2) by positivity)] at k
  refine le_trans ?_ (k.trans (mul_le_mul_of_nonneg_left l ep.le))
  refine le_trans ?_ (Real.le_norm_self _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left p (by positivity)

end Scale

end
end CoulombR12.ClampedField
