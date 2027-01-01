import CoulombR12.FixedCoordinates.Domain

/-! Use exterior and diagonal estimates with independent selected prefixes, before fixing the bulk amplitude. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.FixedCoordinates
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {q : Order H} {p : Scales.Tiny w ε}
open Response
open ExteriorResponse (SelectedPrefix Untriggered Compared)
open Centres (l rgt)
set_option maxRecDepth 4096

theorem uniform (supply : cal.Supply.{0} w.β) (p : Scales.Tiny w ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ k : ℕ,
    ∀ {Λ : Finset ℝ} {d : ℝ}, Dates.Slots w Λ d →
    ∀ᶠ M : ℝ in atTop, 1 ≤ M ∧
    ∀ A : Graph.Settings, ExteriorBounds.Regime w cal A → ∀ β : ℝ, 0 < β →
    ∀ᶠ n : ℕ in atTop, Ready w cal A Λ β d M n ∧
      Response.Uniform p cal A Λ M (Outer.constant cal A M) d D Z k n := by
  filter_upwards [Insertion.all_settings w p.1] with Z bd D dp k Λ d slots
  filter_upwards [PinEstimates.prepare supply slots] with M m
  refine ⟨m.1,?_⟩
  intro A h β bp
  have c := Pruning.charge h.fine h.inflation
  filter_upwards [m.2 A h.tol h.narrow h.gamma h.fine β bp,bd D dp,eventually_ge_atTop 3,
    margins p cal h.fine m.1 dp c, Moments.all_lanes cal A h.tol slots h.fine m.1,
    Moments.comparison cal A w h.shrink, Ordering.automatic p slots h.room cal k M]
    with n mk boundary h₃ a l r j
  exact ⟨@mk,h₃,(Outer.bound cal A M).1,dp,c,a,boundary A (h.spread p),l,r,j⟩

theorem estimates (supply : cal.Supply.{0} w.β) (p : Scales.Tiny w ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 → ∀ k b : ℕ,
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ A : Graph.Settings, ExteriorBounds.Regime w cal A → A.A ≤ a₀ →
    ∀ {Λ : Finset ℝ} {d : ℝ}, Dates.Slots w Λ d → ∀ β : ℝ, 0 < β →
    ∀ᶠ n : ℕ in atTop, Estimates w cal A Λ β ε D Z k b n := by
  filter_upwards [ExteriorResponse.proposition_outside supply p,
    ExteriorResponse.proposition_diag supply p,eventually_ge_atTop (0:ℝ)] with
    Z ext dg zp D dp du k b
  have v : 0 ≤ w.variation Z k b := by
    unfold Coordinates.Range.variation Pins.variationCap
    positivity
  obtain ⟨a₁,p₁,t⟩ := ext D dp du
  obtain ⟨a₂,p₂,u⟩ := dg D dp _ (by linarith : 1 ≤ w.variation Z k b + 2)
  refine ⟨min a₁ a₂,lt_min p₁ p₂,?_⟩
  intro A h low Λ d sl β bp
  filter_upwards [t A h (low.trans (min_le_left ..)) Λ sl.support sl.member β bp,
    u A h (low.trans (min_le_right ..)) Λ sl.support sl.member β bp]
    with n f g P Q T H s one x y
  refine ⟨f s one x y,fun r => ?_⟩
  have l : Scales.levels w (r+1) ≤ w.p.nu :=
    ((Scales.mono w).antitone (Nat.zero_le _)).trans_eq (Scales.start w)
  exact g s _ (Scales.pos w (r+1)).le l

end
end CoulombR12.FixedCoordinates
