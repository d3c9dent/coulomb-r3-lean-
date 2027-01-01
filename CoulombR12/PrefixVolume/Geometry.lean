import CoulombR12.PrefixVolume.Projection

/-! Obtain the coordinate and bridge comparisons in a common parameter regime. Select the threshold for A before the list of slots or M. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PrefixVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open Volume
open FixedCoordinates (Prepared Prefix Measurements)
open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open Coordinates.Range (Scene Order Branch Mode)
variable {n k b i j : ℕ} {α σ D Z d M K₀ ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {δ : Bool}
    {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {t₀ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {cal₀ : Calibration B} {q : Branch H} {m : Mode H}
    {x y z : H.verts} {η s C : ℝ}
open TreeVolume (Ed Times label project putTimes put_eq put_out put_back on_paths changeSet
  change_off change_tracks buffer scene)
variable {v : Times q}
open Restoration (ReadSame read_eq observed Close castPin)
open TreeVolume (Orientation Rows Extra Fixed Cell split cells neighbouring truth preserves
  measurements firm cell)
variable {o : Orientation q} {r : Rows q x}
    {z₀ z₁ : Phases H.verts} {a₀ : State n} {l : Extra q x → Cell}
open TreeVolume (Raw Fits Related align clocks adjust lost decode cast_zero datum decode_preserves rows)
set_option maxRecDepth 4096

structure Geometry (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (Λ : Finset ℝ) (β d M ε D Z : ℝ) (k b n : ℕ) : Prop where
  p : Scales.Tiny w ε
  large : 3 ≤ n
  hm : 1 ≤ M
  read : FixedCoordinates.Ready w cal A Λ β d M n
  bound : BridgeEstimates.Bounds p cal A Λ β M (Outer.constant cal A M) d D Z
    (Scales.maximum w) k n
  small : Restore.Small w cal M D Z k (buffer w b) n
  rates : FixedCoordinates.Estimates w cal A Λ β ε D Z k (buffer w b) n

theorem Geometry.pos (u : Geometry w cal₀ A Λ β d M ε D Z k b n) (η : ℝ) :
    0 < boxScaleP0 n η :=
  boxScaleP0_pos (by exact_mod_cast (show 0 < n from (by have := u.large; omega)))

theorem Geometry.reg (u : Geometry w cal₀ A Λ β d M ε D Z k b n)
    (i : ℕ) (q : Order H) (t : Pins.Times n) (ρ : H.verts → ℝ)
    (U : Set (Sym2 (Fin n))) (Y : Set (Sym2 H.verts)) (o : Bool) (y : State n) :
    Coordinates.Range.Regular (H:=H) (q.scene i t ρ U Y).L y
      (FixedCoordinates.domain w cal₀ A Λ β d M ε D Z k (buffer w b) i q t ρ U Y o y) :=
  FixedCoordinates.regular u.bound.data u.read u.rates i q t ρ U Y o y

theorem geometry (supply : cal.Supply.{0} w.β) (p : Scales.Tiny w ε)
    (curv : Restore.Curvature B) (tiny : w.γ < Scales.maximum w) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 → ∀ k b : ℕ,
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ {Λ : Finset ℝ} {d : ℝ}, Dates.Slots w Λ d →
    ∀ᶠ M : ℝ in atTop, ∀ A : Graph.Settings, ExteriorBounds.Regime w cal A → A.A ≤ a₀ →
    ∀ β : ℝ, 0 < β → ∀ᶠ n : ℕ in atTop, Geometry w cal A Λ β d M ε D Z k b n := by
  filter_upwards [FixedCoordinates.uniform supply p,FixedCoordinates.estimates supply p]
    with Z stage rate D dp du k b
  obtain ⟨a₀,ap,ext⟩ := rate D dp du k (buffer w b)
  refine ⟨a₀,ap,?_⟩
  intro Λ d sl
  filter_upwards [stage D dp k sl] with M m A h low β bp
  filter_upwards [m.2 A h β bp,ext A h low sl β bp,BridgeEstimates.available w cal A Λ d M ε D Z tiny bp,
    Restore.extra cal h.fine,ExteriorBounds.eventually_thresh cal w A,Restore.small w cal M Z k (buffer w b) dp]
    with n data pay reg e t sm
  exact ⟨p,data.2.large,m.1,data.1,⟨curv,h,data.2,le_rfl,tiny,reg,e,t⟩,sm,pay⟩

end
end CoulombR12.PrefixVolume
