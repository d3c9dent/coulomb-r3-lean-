import CoulombR12.Cuts.Component

/-! R12 encounter:cutdiam for simultaneous cuts, including the speed-dependent estimate. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Cuts
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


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
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

open Restoration (Close)

/-- Uniform cut diameter, at all thresholds and all root components. Only the fixed multipliers
in the tolerance have to be chosen before n. -/
theorem cutdiam (F : FlowData a σ) (cal : Calibration F.base)
    (p : Scales.Tiny w ε) (delta : w.δ' ≤ w.p.deltaStar) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ k b : ℕ,
    ∀ A : Graph.Settings, ExteriorBounds.Regime w cal A →
    ∀ {Λ : Finset ℝ} {d M : ℝ}, Dates.Slots w Λ d → 1 ≤ M →
    ∀ C C₀ : ℝ, 0 ≤ C →
    ∀ᶠ n : ℕ in atTop, Graph.Terminal w D Z n → ∀ β : ℝ,
    ∀ {P Q : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
      {H : Full n} {r : ℕ} {q : Order H} {t : Pins.Times n} {ρ : H.verts → ℝ}
      {U : Set (Sym2 (Fin n))} {Y : Set (Sym2 H.verts)} {o : Bool}
      {x : H.verts} {V : Set H.verts} {J : SimpleGraph H.verts} {v q₁ s : ℝ}
      (h : Response.Sample F w cal A Λ β d M ε D Z H hn hc)
      (h' : Response.Sample F w cal A Λ β d M ε D Z H hn hc'),
    Response.Record w F.base A M (Outer.constant cal A M) d Z k b r hn hc q t ρ U Y o →
    Response.Record w F.base A M (Outer.constant cal A M) d Z k b r hn hc' q t ρ U Y o →
    Scales.maximum w ≤ v → 0 < q₁ → q₁ ≤ 1 →
    Route H V x J → Retained (h.twin h') F.base A (q.scene r t ρ U Y) V q₁ →
    Close P Q J (q.scene r t ρ U Y) (C*boxScaleP0 n v) →
    s ∈ common P Q → err P Q x s ≤ C₀*budget A n v q₁ →
    keeps P Q V (diameter A n v q₁) := by
  filter_upwards [Restore.uniform F cal p delta] with Z z D dp k b A h Λ d M sl hm C C₀ cc
  have e : Scales.maximum w ≤ exponent A := (Scales.first_upper w 0 0).trans
    (by unfold exponent; linarith only [h.fine,A.pp])
  have g : w.γ < exponent A := by unfold exponent; linarith only [h.gamma,A.pp]
  filter_upwards [z D dp k b A h sl hm e g,tendsto_natCast_atTop_atTop.eventually
    (limit w cal A (Restore.finalCost w F.base Z k b (4*C) C₀))] with n v₀ fee term β
  intro P Q hn hc hc' H r q t ρ U Y o x V J v q₁ s h h' f f' vp l u
  obtain ⟨a,b⟩ := v₀ term
  exact component a h h' f f' hm b vp cc l u fee

end
end CoulombR12.Cuts
