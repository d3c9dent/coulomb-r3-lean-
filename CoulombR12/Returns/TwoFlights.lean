import CoulombR12.Returns.Square

/-! Integrated two-flight tests (integral:oneextra). Each actual preimage
is taken under its own flow. In particular G may be forced independently of H. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Returns
variable {T R s t u a d p q r A c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

open Overlap (common common_meas geometric_mean)
variable {D B : ℝ} {n : ℕ}

theorem two_flights (h : returnCondition W P) (S : Threshold W μ)
    (hR : 0 < R) (hd : 0 < d) (hD : 0 ≤ D) (he : 0 < η) (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ (K L : Set PhasePoint) (m : IsCompact K) (l : IsCompact L),
      Buffered S c n K → Buffered S c n L → ∀ (H G : Force T) (b b' : Offset D)
      (p : ℝ), (n:ℝ)^(-B) ≤ p →
      (tests T R d).real (common (flight P H b m.measurableSet)
        (flight P G b' l.measurableSet) p) ≤
        (n:ℝ)^η * Real.sqrt ((p+H.cost)^3 * (p+G.cost)^3) := by
  filter_upwards [flight_power h S hR hd hD (half_pos he) hB hc,
    absorb_constant 8 he,eventually_gt_atTop 0] with n g i np K L m l a b H G x y p hp
  have hn : 0 < (n:ℝ) := by exact_mod_cast np
  have pp := (Real.rpow_pos_of_pos hn _).trans_le hp
  have h₀ := H.cost_nn
  have e := geometric_mean (flight P H x m.measurableSet)
    (flight P G y l.measurableSet) R p (away T R d) pp
  refine e.trans ?_
  have bnd := mul_le_mul (g K m a H x p hp) (g L l b G y p hp) measureReal_nonneg (by positivity)
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt bnd) (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [mul_mul_mul_comm,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_right i (Real.sqrt_nonneg _)

theorem cost_factor (hp : 0 < p) (ha : 0 ≤ A) :
    Real.sqrt ((p+A)^3 * (p+0)^3) = p^3 * (1+A/p)^((3:ℝ)/2) := by
  have u : 0 ≤ 1+A/p := by positivity
  rw [add_zero,show p+A = p*(1+A/p) by field_simp,mul_pow,
    mul_right_comm (_^3 : ℝ),← sq,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity : 0 ≤ p^3),Real.sqrt_eq_rpow,← rpow_three (1+A/p),
    ← Real.rpow_mul u,show (3:ℝ)*(1/2) = 3/2 by norm_num]

theorem one_extra (h : returnCondition W P) (S : Threshold W μ)
    (hR : 0 < R) (hd : 0 < d) (hD : 0 ≤ D) (he : 0 < η) (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Set PhasePoint) (m : IsCompact K), Buffered S c n K →
      ∀ (H : Force T) (b b' : Offset D) (p : ℝ), (n:ℝ)^(-B) ≤ p →
      (tests T R d).real (common (flight P H b m.measurableSet)
        (flight P 0 b' m.measurableSet) p) ≤
        (n:ℝ)^η * p^3 * (1+H.cost/p)^((3:ℝ)/2) := by
  filter_upwards [two_flights h S hR hd hD he hB hc,eventually_gt_atTop 0]
    with n g np K m u H x y p hp
  have hn : 0 < (n:ℝ) := by exact_mod_cast np
  have e := g K K m m u u H 0 x y p hp
  rw [Force.cost_zero,cost_factor ((Real.rpow_pos_of_pos hn _).trans_le hp) H.cost_nn,
    ← mul_assoc] at e
  exact e

theorem common_force (h : returnCondition W P) (S : Threshold W μ)
    (hR : 0 < R) (hd : 0 < d) (hD : 0 ≤ D) (he : 0 < η) (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Set PhasePoint) (m : IsCompact K), Buffered S c n K →
      ∀ (H : Force T) (b b' : Offset D) (p : ℝ), (n:ℝ)^(-B) ≤ p →
      (tests T R d).real (common (flight P H b m.measurableSet)
        (flight P H b' m.measurableSet) p) ≤ (n:ℝ)^η * (p+H.cost)^3 := by
  filter_upwards [two_flights h S hR hd hD he hB hc,eventually_gt_atTop 0]
    with n g np K m u H x y p hp
  have hn : 0 < (n:ℝ) := by exact_mod_cast np
  have pp := (Real.rpow_pos_of_pos hn _).trans_le hp
  have hn' := H.cost_nn
  have e := g K K m m u u H H x y p hp
  rw [← sq,Real.sqrt_sq (by positivity)] at e
  exact e

end Returns
end
end CoulombR12
