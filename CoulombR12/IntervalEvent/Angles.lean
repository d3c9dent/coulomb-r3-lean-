import CoulombR12.IntervalEvent.Hit

/-! Apply the angular localization at every listed exponent, including the final one. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalEvent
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
open SimpleGraph PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)
open Reduction
open VelocityTest (name name_ne logOK keptSet)
open Seeds (Compatible graphOf internal)
variable {I₀ J₀ H : Full n} {a₀ : Specification.Route w H}
    {e₁ e₂ : Sym2 (Fin n)}
    (caps : 4*w.α < min A.κ (10*A.a))
    (ep : 0 < η)
open Passages.Angles (centre duration)
variable {s₁ s₂ : ℝ} {l : ℕ}
open Passages.Individual (Isolated)

/-- The last entry of the interval list is needed as well as the entries for
the forest procedure. -/
def Listed (w : Coordinates.Range) (Λ : Finset ℝ) :=
  ∀ l ≤ w.g+1, (Scales.params w l).nu ∈ Λ

lemma fine (g : ExteriorBounds.Regime w cal A) (l : ℕ) :
    3*(Scales.params w l).nu/2 ≤ A.ψ/40 := by
  have u : (Scales.params w l).nu ≤ w.p.nu :=
    ((Scales.mono w).antitone (Nat.zero_le _)).trans_eq (Scales.start w)
  linarith [g.fine,A.pp]

theorem angles (F : FlowData a T) (A : Graph.Settings) (w : Coordinates.Range)
    (cal : Calibration F.base) (g : ExteriorBounds.Regime w cal A)
    (ls : Listed w Λ) (hl : l ≤ w.g+1) :
    ∀ᶠ n : ℕ in atTop, ∀ {B : GroupSystem n} {d M : ℝ},
      Dates.Ready cal A w.p Λ d M B →
      NoStrictPhysicalLocalTests B (Scales.params w l) T A.Tbar A.A →
      Angles.Conclusion F.base B A.ε A.Tbar A.A (Scales.params w l) := by
  obtain ⟨x,hx⟩ := cal.angular A.tp A.ap (Scales.params w l)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)]
    with n a B d M z tests
  rw [←z.size] at a
  rw [g.tol]
  refine hx a z.setup.h0 z.floor (fun e i => z.cert e (g.tol.symm ▸ i))
    (fun e h => g.tol ▸ z.actual.large e h) ?_ tests
  intro e he
  have iso : Isolated F.base e A.ε := g.tol.symm ▸ he
  by_cases m : Marks.marked F.base A.ψ e
  · exact z.test.marked_cap m (z.cert e iso) z.jump (ls l hl)
  intro _
  refine (z.facts e m iso).cap.trans (Real.rpow_le_rpow_of_exponent_le
    (by linarith [z.setup.n₃]) ?_)
  linarith [fine g l]

end
end CoulombR12.IntervalEvent
