import CoulombR12.Unforced.Measured

/-! The remaining uniform margin after extracting the graph inverse and paying both launch volume bounds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Unforced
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
open TreeVolume
open Primitive (Signal Accurate full)
open Flight (Billed)
open Comparison (region bound)
open LaunchTest (actual ordinary fine coarse test)
open scoped Interval
variable {p : RoughPin} {z : PhasePoint} {g : ℝ → R3} {P : Density T}
    {τ Q y₀ u ξ : ℝ} {U : Pins.Calibration} {K₀ : KeplerSolution}
    {r₀ : LocalEdge B} {H : Force T}
attribute [local irreducible] Force.go

open FirstEquality (power power_le power_plus)
open Flight (cost tolerance gap)
variable {E : Set PhasePoint} {c q θ : ℝ} {H₁ : Full n}
    {a₀ : Specification.Route w H₁}

def gain : ℝ := 0.0000001

lemma price (np : 0 < (n:ℝ)) (cp : 0 ≤ C)
    (h : Billed C ((n:ℝ)^q) E) :
    volume E ≤ ENNReal.ofReal C * power n (q*2.03) := by
  obtain ⟨_,f,d⟩ := h
  rw [←Real.rpow_mul np.le] at d
  refine le_trans (ENNReal.ofReal_toReal f).symm.le ?_
  rw [power,←ENNReal.ofReal_mul cp]
  exact ENNReal.ofReal_le_ofReal d

lemma price_large (F : FlowData a T) (p : RoughPin) (np : 0 < (n:ℝ)) (cp : 0 ≤ C)
    (u : Billed C (2*coarse n) E) :
    volume (bundle F E n p) ≤ ENNReal.ofReal (6*C*2^(2.03:ℝ)) *
      power n ((-(0.001:ℝ))*2.03) := by
  obtain ⟨m,f,d⟩ := bundle_cost F p n u
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (coarse_pos np).le,←mul_assoc] at d
  exact price np (by positivity) ⟨m,f,d⟩

theorem medium (nn : 1 ≤ (n:ℝ)) (h : cost w ≤ 0.000000001)
    (c : χ ≤ 1-h₀) :
    power n (cost w - (χ-Flight.gap)) * power n ((-0.499:ℝ)*(1-χ)*2.03) ≤
      power n (-1-gain) := by
  rw [←power_plus (zero_lt_one.trans_le nn)]
  apply power_le nn
  norm_num [gain,Flight.gap,h₀] at c ⊢
  linarith

theorem large (nn : 1 ≤ (n:ℝ)) (h : cost w ≤ 0.000000001) :
    power n (cost w - (1-h₀)) * power n ((-(0.001:ℝ))*2.03) ≤
      power n (-1-gain) := by
  rw [←power_plus (zero_lt_one.trans_le nn)]
  apply power_le nn
  norm_num [gain,h₀];linarith

end
end CoulombR12.Unforced
