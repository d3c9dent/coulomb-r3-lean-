import CoulombR12.FixedCoordinates.Measurements

/-! Injectivity and the full smooth Jacobian at fixed measurement times for every witness of the stated physical data. -/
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

open scoped ContDiff

/-- Proposition p:coordinates, with arbitrary fixed orientations.
The derivative is that of the smooth map on the free initial phases.
The existential prefix and its endpoint occur only in the membership
condition on the set, never in the differentiated expression. -/
theorem proposition_coordinates (supply : cal.Supply.{0} w.β) (p : Scales.Tiny w ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 → ∀ k b : ℕ,
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ {Λ : Finset ℝ} {d : ℝ}, Dates.Slots w Λ d →
    ∀ᶠ M : ℝ in atTop, ∀ A : Graph.Settings, ExteriorBounds.Regime w cal A → A.A ≤ a₀ →
    ∀ β : ℝ, 0 < β → ∀ᶠ n : ℕ in atTop,
    ∀ {H : Full n} (r : ℕ) (q : Order H) (t : Pins.Times n) (ρ : H.verts → ℝ)
      (U : Set (Sym2 (Fin n))) (Y : Set (Sym2 H.verts)) (o : Bool) (y : State n)
      (s : H.verts → Bool),
      let S := locus w cal A Λ β d M ε D Z k b r q t ρ U Y o y
      let f := orient s ∘ (q.scene r t ρ U Y).L.measure y
      InjOn f S ∧ ∀ x ∈ S, ContDiffAt ℝ ∞ f x ∧ 1/2 ≤ |(fderiv ℝ f x).det| := by
  filter_upwards [uniform supply p,estimates supply p] with Z stage rate D dp du k b
  obtain ⟨a₀,ap,ext⟩ := rate D dp du k b
  refine ⟨a₀,ap,?_⟩
  intro Λ d sl
  filter_upwards [stage D dp k sl] with M m A reg low β bp
  filter_upwards [m.2 A reg β bp,ext A reg low sl β bp] with n ready pay H r q t ρ U Y o y s
  have h := oriented (regular ready.2 ready.1 pay r q t ρ U Y o y) s
  intro S f
  have sub : S ⊆ domain w cal A Λ β d M ε D Z k b r q t ρ U Y o y :=
    inclusion ready.2 ready.1
  exact ⟨h.1.mono sub,fun x hx => h.2 x (sub hx)⟩

end
end CoulombR12.FixedCoordinates
