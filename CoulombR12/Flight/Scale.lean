import CoulombR12.Seeds.Charge

/-! Uniform launch comparison scales, retaining the square root of the incident weight. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Flight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Restoration (R Rp)

def precision : ℝ := 0.000000001

def scale (n : ℕ) (χ : ℝ) := R precision n * (n:ℝ)^(χ/2)

def tolerance (n : ℕ) (χ : ℝ) := (n:ℝ)^(-(0.499:ℝ)*(1-χ))

lemma precision_pos : 0 < precision := by norm_num [precision]

lemma scale_nn (n : ℕ) (χ : ℝ) : 0 ≤ scale n χ := by unfold scale R;positivity

lemma start (nn : 1 ≤ (n:ℝ)) (cp : 0 ≤ χ) : R precision n ≤ scale n χ :=
  le_mul_of_one_le_right (Rp _ (zero_lt_one.trans_le nn)).le (Real.one_le_rpow nn (by positivity))

lemma trace (cp : 0 < C) (dp : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ χ r : ℝ, r ≤ (n:ℝ)^χ →
      C * Real.sqrt (D*Real.log n*r/n) ≤ scale n χ := by
  filter_upwards [Restoration.trace_middle precision_pos cp dp,eventually_ge_atTop 3] with n h l χ r z
  have n₃ : 3 ≤ (n:ℝ) := by exact_mod_cast l
  have nn : 1 ≤ (n:ℝ) := by linarith
  have np := zero_lt_one.trans_le nn
  have g := log_pos_of_three_le n₃
  have q := h 1 (Real.one_le_rpow nn precision_pos.le)
  rw [mul_one] at q
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left z (by positivity)) np.le)) cp.le) ?_
  rw [mul_div_right_comm,Real.sqrt_mul (by positivity),← mul_assoc,
    Real.sqrt_eq_rpow ((n:ℝ)^χ),←Real.rpow_mul np.le,show χ*((1:ℝ)/2) = χ/2 by ring]
  exact mul_le_mul_of_nonneg_right q (by positivity)

lemma fits (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ χ : ℝ, χ ≤ 1-Monitor.h₀ →
      C * scale n χ ≤ tolerance n χ := by
  filter_upwards [Subpower.const C 0.000000008 (by norm_num),eventually_ge_atTop 1] with n p h χ z
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have np := zero_lt_one.trans_le nn
  refine (mul_le_mul_of_nonneg_right p (scale_nn _ _)).trans ?_
  rw [scale,R,←Real.rpow_add np,←Real.rpow_add np]
  apply Real.rpow_le_rpow_of_exponent_le nn
  norm_num [precision,Monitor.h₀] at *
  linarith

end
end CoulombR12.Flight
