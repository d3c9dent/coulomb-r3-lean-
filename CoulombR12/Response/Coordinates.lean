import CoulombR12.ExteriorBounds.Outside

/-! R12 p:coordinates. The exterior and diagonal propagation estimates have both been discharged. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Response
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior
open Centres (Side Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n}
open Centres (Model bill adj adj_nn allowance portion)

open CycleMix (Active History)


attribute [local irreducible] Sync.size
variable {R : Rules (Fin n)} {m k : ℕ}


open ExteriorBounds (Regime)

theorem proposition_coordinates (F : FlowData a σ) (cal : Calibration F.base)
    (p : Scales.Tiny w ε) (delta : w.δ' ≤ w.p.deltaStar) :
    ∀ᶠ Z : ℝ in atTop, ∀ D₀ : ℝ, 0 < D₀ → D₀ ≤ 1 → ∀ k b : ℕ,
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ A : Settings, Regime w cal A → A.A ≤ a₀ →
    ∀ {Λ : Finset ℝ} {d M : ℝ}, Dates.Slots w Λ d → 1 ≤ M →
    ∀ᶠ n : ℕ in atTop, Graph.Terminal w D₀ Z n → ∀ β : ℝ,
      CoordinatesOK F w cal A Λ β d M ε D₀ Z k b n := by
  have ez := (ExteriorBounds.tiny p).2
  filter_upwards [ExteriorBounds.outside F cal p delta,Centres.propagation F p cal delta w.ζ ez,
    Insertion.all_settings w p.1,eventually_ge_atTop 0] with Z ext dg bd zp D₀ dp du k b
  have v : 0 ≤ w.variation Z k b := by
    unfold Coordinates.Range.variation Pins.variationCap
    positivity
  obtain ⟨a₁,p₁,t⟩ := ext D₀ dp du
  obtain ⟨a₂,p₂,u⟩ := dg D₀ dp _ v
  refine ⟨min a₁ a₂,lt_min p₁ p₂,?_⟩
  intro A h low Λ d M s hm
  have c := Pruning.charge h.fine h.inflation
  filter_upwards [t A h (low.trans (min_le_left ..)) s hm,
    u A h.inheritZ (low.trans (min_le_right ..)) h.bar h.tol h.narrow h.gamma h.fine h.inflation Λ,
    bd D₀ dp,eventually_ge_atTop 3,margins p cal h.fine hm dp c,
    Moments.all_lanes cal A h.tol s h.fine hm,Moments.comparison cal A w h.shrink,
    Ordering.automatic p s h.room cal k M] with n out diag boundary h₃ m l r j term β H
  have e : Insertion.Boundary w A D₀ Z ε n := boundary A (h.spread p)
  have tests : Uniform p cal A Λ M (Outer.constant cal A M) d D₀ Z k n :=
    ⟨h₃,(Outer.bound cal A M).1,dp,c,m,e,l,r,j⟩
  exact injective (H:=H) tests (diag term e β d M) (out term β)

end
end CoulombR12.Response
