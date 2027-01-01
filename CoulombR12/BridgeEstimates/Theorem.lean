import CoulombR12.BridgeEstimates.Maximum

/-! Comparison after restoring an arbitrary connected set of deleted edges. The two histories can have different endpoints. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.BridgeEstimates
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
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration B} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}
open Restore
open FixedCoordinates (Prefix Prepared Measurements)
set_option maxRecDepth 4096

open Restoration (ReadSame Close)

def Restores (w : Coordinates.Range) (cal : Calibration B)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z : ℝ) (k b n : ℕ) :=
  ∀ {P Q : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {H : Full n} {r : ℕ} {q : Order H} {t : Pins.Times n} {ρ : H.verts → ℝ}
    {U : Set (Sym2 (Fin n))} {Y : Set (Sym2 H.verts)} {o : Bool}
    {x : H.verts} {J : SimpleGraph H.verts} {v C : ℝ},
    Prefix w cal A Λ β ε D Z r H hn hc →
    Prefix w cal A Λ β ε D Z r H hn hc' →
    Measurements w cal A M d Z k b r hn hc q t ρ U Y o →
    Measurements w cal A M d Z k b r hn hc' q t ρ U Y o →
    Scales.maximum w ≤ v → 0 ≤ C → J ≤ H.coe → J.Connected → q.z x = x →
    ReadSame (q.scene r t ρ U Y) x P Q →
    Close P Q J (q.scene r t ρ U Y) (C*boxScaleP0 n v) →
    Accuracy w B Z v C k b H P Q

/-- The field need only satisfy the mixed finite difference bound.
All estimates are uniform in the restored scale exponent v ≥ b₊. -/
theorem with_curvature (supply : cal.Supply.{0} w.β) (p : Scales.Tiny w ε)
    (curv : Curvature B) (tiny : w.γ < Scales.maximum w) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ k b : ℕ,
    ∀ {Λ : Finset ℝ} {d : ℝ}, Dates.Slots w Λ d →
    ∀ᶠ M : ℝ in atTop, ∀ A : Graph.Settings, ExteriorBounds.Regime w cal A →
    ∀ β : ℝ, 0 < β → ∀ᶠ n : ℕ in atTop, Restores w cal A Λ β d M ε D Z k b n := by
  filter_upwards [FixedCoordinates.uniform supply p] with Z stage D dp k b Λ d sl
  filter_upwards [stage D dp k sl] with M m A h β bp
  filter_upwards [m.2 A h β bp,available w cal A Λ d M ε D Z tiny bp,extra cal h.fine,
    ExteriorBounds.eventually_thresh cal w A,small w cal M Z k b dp] with n data reg e t sm
  have bound : Bounds p cal A Λ β M (Outer.constant cal A M) d D Z (Scales.maximum w) k n :=
    ⟨curv,h,data.2,le_rfl,tiny,reg,e,t⟩
  intro P Q hn hc hc' H r q t₀ ρ U Y o x J v C z z' f g lo cc sub con root read close
  have u : Prepared w cal A Λ β d M ε D Z r H hn hc := ⟨z,data.1 z.input.prior⟩
  have u' : Prepared w cal A Λ β d M ε D Z r H hn hc' := ⟨z',data.1 z'.input.prior⟩
  exact accuracy (u.twin u') x cc (compare_all bound u u' (f.record u data.2)
    (g.record u' data.2) m.1 sm lo cc sub con root read close)

/-- Proposition p:restore for the classical background, with arbitrary
exterior initial data and no first stopping time hypothesis. -/
theorem proposition_restore (F : FlowData a σ) (p : Scales.Tiny w ε)
    (tiny : w.γ < Scales.maximum w) :
    ∃ cal : Calibration F.base, cal.Supply.{0} w.β ∧
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ k b : ℕ,
    ∀ {Λ : Finset ℝ} {d : ℝ}, Dates.Slots w Λ d →
    ∀ᶠ M : ℝ in atTop, ∀ A : Graph.Settings, ExteriorBounds.Regime w cal A →
    ∀ β : ℝ, 0 < β → ∀ᶠ n : ℕ in atTop, Restores w cal A Λ β d M ε D Z k b n := by
  obtain ⟨cal,supply⟩ := Calibration.exists_uniform.{0} F.base w.β
  exact ⟨cal,supply,with_curvature supply p (curvature F) tiny⟩

end
end CoulombR12.BridgeEstimates
