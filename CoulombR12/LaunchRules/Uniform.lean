import CoulombR12.LaunchRules.Stopped
import CoulombR12.Assembly.Fan

/-! The path price holds eventually for the same parameters as the original full estimates. There is no independent launch hypothesis. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.LaunchRules
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)

open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}
open Returns (Weights Threshold growth growth_pos)
open Exceptional (domainSize domain_pos)
open Comparison (region bound monitor)
open FreeLaunch (Rules half Target FollowsPrefix)
variable {W₀ : Weights} {c : ℝ} {m : ℕ} {S : Threshold W₀ (Initial.law F.extended)}

open CoulombR3.Section2.Particles CoulombR3.Section3.Orbit
open Passages
open Integrals (Parameters)
variable {r₁ : Coordinates.Range} {u₀ : Graph.Settings} {M₀ : ℕ}
  {G : ∀ l, Set (State l)}
  (g : Parameters F S r₁ u₀ c d D m M₀ G) (cp : 1 ≤ C) (h : Fits F S C c n)

open LaunchPath (Bins cost coefficient)
open Returns (Admissible)

def Statement (g : Parameters F S r₁ u₀ c d D m M₀ G) (cp : 1 ≤ C) (n : ℕ) :=
  ∃ h : Fits F S C c n, ∀ (E : ℝ), 0 ≤ E → ∀ (M : ℕ) (i j : Bin n C) (l : Bins n C),
    l.length + 2 ≤ M →
    Measurable (uncurry fun x w => cost (rules g cp h) i j x w l) ∧
    ∀ x w : PhasePoint, (l = [] → (n:ℝ)^(-(1/3:ℝ)) ≤ E*dist x w) →
      cost (rules g cp h) i j x w l ≤ ENNReal.ofReal
        (coefficient F C E M * ((LaunchPrice.base n)⁻¹)^2 * (n:ℝ)^(-Initial.ud))

theorem eventually_path : ∀ᶠ n : ℕ in atTop, Statement g cp n := by
  filter_upwards [fits F S C g.cp.cp] with n v
  refine ⟨v,?_⟩
  intro E en M i j l len
  exact ⟨LaunchPath.cost_m (rules g cp v) i j l,
    fun x w => LaunchPath.launch_W (rules g cp v) i j x w l en len⟩

/-- The same graph parameters work for all fixed path lengths. The
quantifier for the fan cutoff precedes the choice of graph accuracy. -/
theorem launch_W (F : FlowData a T) (hw : Admissible W₀ F.toDensity) :
    ∃ M₀ : ℕ, ∀ (r₁ : Coordinates.Range) (u₀ : Graph.Settings), Initial.fineMark u₀.ψ →
      ∃ (S : Threshold W₀ (Initial.law F.extended)) (c d D : ℝ) (m : ℕ)
        (G : ∀ n, Set (State n)) (g : Parameters F S r₁ u₀ c d D m M₀ G),
        ∀ (C : ℝ) (cp : 1 ≤ C), ∀ᶠ n : ℕ in atTop, Statement g cp n := by
  obtain ⟨B,b⟩ := Assembly.uniform F hw
  refine ⟨B,?_⟩
  intro r₁ u₀ η
  obtain ⟨S,c,d,D,m,G,g⟩ := b r₁ u₀ η
  exact ⟨S,c,d,D,m,G,g,fun _ u => eventually_path g u⟩

end
end CoulombR12.LaunchRules
