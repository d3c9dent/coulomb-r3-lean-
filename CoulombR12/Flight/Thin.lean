import CoulombR12.Flight.Scale

/-! Initial exclusion with the third layer as the target under the strict product law. -/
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

def little : ℝ := 1/10000

lemma small (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * scale n little ≤ fine n := by
  filter_upwards [Subpower.const C 0.0005 (by norm_num),eventually_ge_atTop 1] with n p h
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have np := zero_lt_one.trans_le nn
  refine (mul_le_mul_of_nonneg_right p (scale_nn _ _)).trans ?_
  rw [scale,Restoration.R,←Real.rpow_add np,←Real.rpow_add np]
  apply Real.rpow_le_rpow_of_exponent_le nn
  norm_num [little,precision]

def Parent (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (c₀ d₁ D₁ : ℝ) (m₁ n : ℕ) (x : State n) :=
  ∀ i, ‖x i‖ ≤ bound F c₀ →
    test F.toDensity (region F S c₀ n 3) (bound F c₀) d₁ D₁ m₁ (2*fine n)
      (ordinary F.toDensity (x i)) T < LaunchTest.tolerance n

def Safe (F : FlowData a T) (S : Threshold W (Initial.law F.extended)) (c₀ : ℝ) :=
  ∀ n, ∀ z ∈ region F S c₀ n 3, S.s n/2 ≤ W.Γ z

theorem external (h : returnCondition W F.toDensity) (cp : 0 < c₀)
    (dp : 0 < d₁) (dn : 0 ≤ D₁) (safe : Safe F S c₀) (m₁ : ℕ) :
    High F.extended (Parent F S c₀ d₁ D₁ m₁) := by
  have ln : 0 ≤ bound F c₀ := by unfold bound;linarith [F.hc₀]
  apply High.realBound (Decay.unit (show (0:ℝ) < 0.01 by norm_num))
  filter_upwards [LaunchTest.independent F.origin.2 ln dn dp h S m₁
    (show (0:ℝ) < 2 by norm_num)] with n a
  obtain ⟨E,_,g,t⟩ := a _ (Comparison.range F S cp n 3 le_rfl) (safe n)
  let := F.prob
  rw [Initial.iid_eq]
  exact (measureReal_mono (show {y | ¬Parent F S c₀ d₁ D₁ m₁ n y} ⊆ E from
    fun y m => Classical.byContradiction fun e => m (t y e))).trans g

theorem room (F : FlowData a T) (S : Threshold W (Initial.law F.extended)) (cp : 0 < c₀)
    (p : 0 < δ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^(-δ) ≤ c₀*S.s n := by
  filter_upwards [S.beats zero_le_one p (C/c₀)] with n q
  rwa [Real.rpow_one,div_mul_eq_mul_div,div_le_iff₀ cp,mul_comm (S.s n)] at q

end
end CoulombR12.Flight
