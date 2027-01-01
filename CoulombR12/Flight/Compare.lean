import CoulombR12.Flight.Exclude

/-! Stability for every perturbed launch in the initial phase ball, uniformly over weights. -/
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

open CoulombR3.Section3.Stop (Decay)
open Comparison (region bound)
open LaunchTest (actual ordinary fine coarse test)
variable {z : PhasePoint} {X₀ : Set (State n)}
    {x₁ : X} {K : Set PhasePoint}
open Restoration (R Rp)
variable {p : ℝ} {E : Set PhasePoint} {x₀ : PhasePoint}

lemma compare {Y : Curve} (st : s ≤ T)
    (h : ∀ u ∈ Icc 0 s, dist (Y u) (ordinary F.toDensity x₀ u) ≤ C * scale n χ)
    (cp : 0 ≤ χ) (nn : 1 ≤ (n:ℝ)) (j : dist z x₀ ≤ R precision n) :
    ∀ u ∈ Icc 0 s, dist (Y u) (ordinary F.toDensity z u) ≤
      (C+growth F.toDensity) * scale n χ := by
  intro u hu
  have ut : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans st⟩
  have m := move_bound F.toDensity (left_mem_Icc.mpr F.origin.2) ut x₀ z
  rw [Prod.dist_eq,dist_comm x₀] at m
  rw [add_mul]
  exact (dist_triangle _ (ordinary F.toDensity x₀ u) _).trans
    (add_le_add (h u hu) (((le_max_left ..).trans m).trans
      (mul_le_mul_of_nonneg_left (j.trans (start nn cp)) (growth_pos _).le)))

lemma half_fit (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ χ, little ≤ χ → χ ≤ 1-h₀ →
      C * scale n χ + fine n ≤ tolerance n χ := by
  filter_upwards [fits (2*C),Subpower.const 2 0.00004 (by norm_num),
    eventually_gt_atTop 0] with n h i j χ l m
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast j
  have np := zero_lt_one.trans_le nn
  have u : 2 * fine n ≤ tolerance n χ := by
    refine (mul_le_mul_of_nonneg_right i (show 0 ≤ fine n by unfold fine;positivity)).trans ?_
    rw [fine,←Real.rpow_add np]
    apply Real.rpow_le_rpow_of_exponent_le nn
    unfold little at l;linarith
  linarith only [u,h χ m]

lemma radial (F : FlowData a T) (S : Threshold W (Initial.law F.extended)) (cp : 0 < c₀) :
    ∀ᶠ n : ℕ in atTop, ∀ z x₀ : PhasePoint, x₀ ∈ Initial.inner F S n →
      dist z x₀ ≤ R precision n → ‖z‖ ≤ bound F c₀ := by
  filter_upwards [room F S cp (show (0:ℝ) < 0.499999999 by norm_num) 1] with n h z x₀ e d
  have k := mem_closedBall_zero_iff.mp (Initial.inner_bound F S n e)
  have b : R precision n ≤ c₀ := by
    refine le_trans ?_ (h.trans (mul_le_of_le_one_right cp.le (S.bound n)))
    norm_num [R,precision]
  rw [dist_eq_norm] at d
  unfold bound
  linarith only [cp,k,d,b,norm_sub_norm_le z x₀]

end
end CoulombR12.Flight
