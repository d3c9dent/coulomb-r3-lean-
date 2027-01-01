import CoulombR12.Flight.Individual
import CoulombR12.Flight.Thin

/-! The low incident weight alternative in the first launch test is impossible. -/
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

def Fails (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (c₀ d₁ D₁ : ℝ) (m₁ : ℕ) (x : Free n) (i : Fin n) (s p : ℝ) :=
  LaunchTest.tolerance n ≤ test F.toDensity (region F S c₀ n 2)
    (bound F c₀) d₁ D₁ m₁ p (actual F.origin.2 i x) s

lemma buffer (h : ρ ≤ c₀*S.s n) :
    LaunchTest.buffer (region F S c₀ n 2) (region F S c₀ n 3) ρ :=
  fun _ hz _ e => S.next_layer hz (e.trans h)

theorem exclude (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (sml : w.γ < precision) (δ : w.δ' ≤ w.p.deltaStar) (cp : 0 < c₀)
    (dn : 0 ≤ D₁) (d₁ : ℝ) (m₁ : ℕ) (A : Graph.Settings) :
    ∀ᶠ n : ℕ in atTop, ∀ {B : GroupSystem n} {w₀ : Targets} {D Z : ℝ} {Λ : Finset ℝ}
      {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n},
      Stopped F w A D Z Λ w₀ hn hc x →
      Graph.Start F.base w w.c A.ψ (trial F.extended n) x.val →
      Graph.Terminal w D Z n → Parent F S c₀ d₁ D₁ m₁ n x.val → ∀ i,
      x.val i ∈ Initial.inner F S n → Light B T A i little →
      ¬Fails F S c₀ d₁ D₁ m₁ x i B.t₁ (fine n) := by
  filter_upwards [individual F w A sml,small (growth F.toDensity * fee F w),
    room F S cp (show (0:ℝ) < 0.499 by norm_num) 1] with n a b r B w₀ D Z Λ hn hc x h g t p i e l
  have k := (mem_closedBall_zero_iff.mp (Initial.inner_bound F S n e)).trans
    (show F.c₀ ≤ bound F c₀ by unfold bound;linarith)
  rw [mul_assoc] at b
  rw [one_mul] at r
  have d := a h g δ t i little (by norm_num [little]) l
  exact (LaunchTest.exclude d (buffer (b.trans r)) (by linarith)
    dn (mul_nonneg (fee_pos F w).le (scale_nn _ _)) (by unfold fine;positivity)
    h.first.mem.2 (p _ k)).not_ge

end
end CoulombR12.Flight
