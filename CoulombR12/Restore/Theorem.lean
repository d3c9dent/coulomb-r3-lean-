import CoulombR12.Restore.Result

/-! R12 p:restore on arbitrary normalized intervals. The threshold is independent of the measurements, histories and bridge tolerance. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restore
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

open Restoration (dx kick_cont kick_le small_norm)
open PinMoment (pathIntegral)
variable {V : Set H.verts} {L : ℝ}

open Restoration (width width_nn Bridges count_trail linkAt no_repeat deleted_bill Close segment backwards
  edge_eq dv err_c phase_nn apart)
variable {X M₀ u₀ : ℝ} {J₀ : SimpleGraph H.verts}

open PinMoment (hν)
variable {E G H₀ R₁ : ℝ}

open Restoration (fraction)
variable {P₀ C₀ : ℝ}

open Restoration (ReadSame)

def Restored (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z : ℝ) (k b n : ℕ) :=
  ∀ {P Q : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {H : Full n} {r : ℕ} {q : Order H} {t : Pins.Times n} {ρ : H.verts → ℝ}
    {U : Set (Sym2 (Fin n))} {Y : Set (Sym2 H.verts)} {o : Bool}
    {x : H.verts} {J : SimpleGraph H.verts} {v C : ℝ},
    Response.Sample F w cal A Λ β d M ε D Z H hn hc →
    Response.Sample F w cal A Λ β d M ε D Z H hn hc' →
    Response.Record w F.base A M (Outer.constant cal A M) d Z k b r hn hc q t ρ U Y o →
    Response.Record w F.base A M (Outer.constant cal A M) d Z k b r hn hc' q t ρ U Y o →
    Scales.maximum w ≤ v → 0 ≤ C → J ≤ H.coe → J.Connected → q.z x = x →
    ReadSame (q.scene r t ρ U Y) x P Q →
    Close P Q J (q.scene r t ρ U Y) (C*boxScaleP0 n v) →
    Result w F.base Z v C k b r H P Q

theorem uniform (F : FlowData a σ) (cal : Calibration F.base) (p : Scales.Tiny w ε)
    (delta : w.δ' ≤ w.p.deltaStar) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ k b : ℕ,
    ∀ A : Graph.Settings, ExteriorBounds.Regime w cal A →
    ∀ {Λ : Finset ℝ} {d M η : ℝ}, Dates.Slots w Λ d → 1 ≤ M →
      Scales.maximum w ≤ η → w.γ < η →
    ∀ᶠ n : ℕ in atTop, Graph.Terminal w D Z n →
      Uniform p F cal A Λ M (Outer.constant cal A M) d D Z η k n ∧
      Small w cal M D Z k b n := by
  filter_upwards [Insertion.all_settings w p.1] with Z bd D dp k b A h Λ d M η s hm he ha
  have c := Pruning.charge h.fine h.inflation
  filter_upwards [bd D dp,eventually_ge_atTop 3,Response.margins p cal h.fine hm dp c,
    Moments.all_lanes cal A h.tol s h.fine hm,Moments.comparison cal A w h.shrink,
    Ordering.automatic p s h.room cal k M,ready F w cal A Λ d M ε D Z ha delta,
    extra cal h.fine,ExteriorBounds.eventually_thresh cal w A,small w cal M Z k b dp]
    with n boundary h₃ m l r j v x t sm term
  exact ⟨⟨h,⟨h₃,(Outer.bound cal A M).1,dp,c,m,boundary A (h.spread p),l,r,j⟩,
    he,ha,v term,x,t⟩,sm⟩

/-- R12 p:restore, including both rules for the prescribed deletion. The exponent may
be b₊ or any larger number. In particular this applies to the ordinary value 2λ. -/
theorem proposition_restore (F : FlowData a σ) (cal : Calibration F.base)
    (p : Scales.Tiny w ε) (delta : w.δ' ≤ w.p.deltaStar) (tiny : w.γ < Scales.maximum w) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ k b : ℕ,
    ∀ A : Graph.Settings, ExteriorBounds.Regime w cal A →
    ∀ {Λ : Finset ℝ} {d M : ℝ}, Dates.Slots w Λ d → 1 ≤ M →
    ∀ᶠ n : ℕ in atTop, Graph.Terminal w D Z n → ∀ β : ℝ,
      Restored F w cal A Λ β d M ε D Z k b n := by
  filter_upwards [uniform F cal p delta] with Z u D dp k b A h Λ d M s hm
  filter_upwards [u D dp k b A h s hm le_rfl tiny] with n g term β
  obtain ⟨t,m⟩ := g term
  intro P Q hn hc hc' H r q t₀ ρ U Y o x J v C z z' f f'
  exact result t z z' f f' hm m

end
end CoulombR12.Restore
