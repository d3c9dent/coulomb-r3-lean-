import CoulombR12.Unforced.Screen

/-! One measurable phase set for either orientation of the fixed relative pin and the idle case. -/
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

open Comparison (Facts strongPin)
open Passages.Angles
variable (h : Stopped F w A D Z Λ w₀ hn hc x)
    (facts : Facts cal w A B) (strong : strongPin B T A r₀)
variable (acc : Accurate full F w A B) (sig : Signal full B a T C A i g)
variable {E : Set PhasePoint} {c : ℝ}

def bundle (F : FlowData a T) (E : Set PhasePoint) (n : ℕ) (p : RoughPin) :=
  double F (show Integrable (0 : ℝ → R3) from integrable_zero ..) E ∪
  (double F (Kick.force_int n T p) E ∪ double F (Kick.force_int n T (Kick.flip p)) E)

lemma union {E₁ E₂ : Set PhasePoint} (a : Billed c r E₁) (b : Billed C r E₂) :
    Billed (c+C) r (E₁ ∪ E₂) := by
  refine ⟨a.1.union b.1,ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨a.2.1,b.2.1⟩)
    (measure_union_le ..),?_⟩
  rw [add_mul]
  exact (measureReal_union_le ..).trans (add_le_add a.2.2 b.2.2)

lemma bundle_cost (F : FlowData a T) (p : RoughPin) (n : ℕ) (a : Billed c r E) :
    Billed (6*c) r (bundle F E n p) := by
  rw [show 6*c = 2*c+(2*c+2*c) by ring]
  exact union (double_cost _ _ a) (union (double_cost _ _ a) (double_cost _ _ a))

end
end CoulombR12.Unforced
