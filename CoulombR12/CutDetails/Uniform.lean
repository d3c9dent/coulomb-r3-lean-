import CoulombR12.CutDetails.Retain
import CoulombR12.PrefixCuts.Theorem

/-! Uniform form for arbitrary pairs of admitting histories and their retained component. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CutDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 Restore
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

open FixedCoordinates (Prepared)
open Cuts (exponent)
variable {q₁ : ℝ} {i₀ j₀ : Fin n}

open PrefixCuts (Anchored project)
open Successive (Projection Changed left)
open PrefixVolume (Presented)
open TreeVolume (Ed Times scene buffer Orientation Related Fits)
set_option maxRecDepth 4096

def Exact (w : Coordinates.Range) (cal : Calibration B)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z C₀ : ℝ) (k b n : ℕ) :=
  ∀ {P Q : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {H : Full n} {i : ℕ} {q : Branch H} {m : Coordinates.Range.Mode H} {o : Bool}
    {v₁ v₂ : Times q} {t₀ t'₀ : H.verts → ℝ} {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)}
    {root parent child : H.verts} {v : ℝ} {α : Orientation q} {use : Set (Ed q)}
    {tags weak : Set (Sym2 H.verts)} {y₁ y₂ : Phases (Ed q) × PhasePoint},
    Anchored q i root parent tags weak v₁ v₂ t₀ t'₀ U Y₀ → Scales.maximum w ≤ v →
    Presented w cal A Λ β d M ε D Z k b i q m o v₁ t₀ U Y₀ P →
    Presented w cal A Λ β d M ε D Z k b i q m o v₂ t'₀ U Y₀ Q →
    Fits α use v₁ (scene q i v₁ t₀ U Y₀) →
    Related α root use v₁ (scene q i v₁ t₀ U Y₀) (boxScaleP0 n v) P y₁ →
    Related α root use v₂ (scene q i v₂ t'₀ U Y₀) (boxScaleP0 n v) Q y₂ →
    Projection q U root parent child tags weak v₁ v₂ y₁ y₂ v C₀ →
    Changed B A H hn hc weak → Changed B A H hn hc' weak →
    parent ≠ root →
      Estimate w B A D Z v 1 8 (2*C₀) k (buffer w b) i P Q H (left q.tree root tags weak)

theorem all_sections (supply : cal.Supply.{0} w.β) (p : Scales.Tiny w ε)
    (curv : Curvature B) (tiny : w.γ < Scales.maximum w) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ k b : ℕ,
    ∀ {Λ : Finset ℝ} {d : ℝ}, Dates.Slots w Λ d →
    ∀ᶠ M : ℝ in atTop, ∀ A : Graph.Settings, ExteriorBounds.Regime w cal A →
    ∀ β : ℝ, 0 < β → ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ᶠ n : ℕ in atTop,
      Exact w cal A Λ β d M ε D Z C₀ k b n := by
  filter_upwards [FixedCoordinates.uniform supply p] with Z stage D dp k b Λ d sl
  filter_upwards [stage D dp k sl] with M m A h β bp C₀ cp
  filter_upwards [m.2 A h β bp,BridgeEstimates.available w cal A Λ d M ε D Z tiny bp,
    Restore.extra cal h.fine,ExteriorBounds.eventually_thresh cal w A,
    Restore.small w cal M Z k (buffer w b) dp,room w B A,
    tendsto_natCast_atTop_atTop.eventually
      (Cuts.limit w cal A (Restore.finalCost w B Z k (buffer w b) 8 (2*C₀)))]
    with n data reg x t sm fee l
  have u : BridgeEstimates.Bounds p cal A Λ β M (Outer.constant cal A M) d D Z
      (Scales.maximum w) k n := ⟨curv,h,data.2,le_rfl,tiny,reg,x,t⟩
  intro P Q hn hc hc' H i q m₁ o v₁ v₂ t₀ t'₀ U Y₀ root parent child v α use tags weak y₁ y₂
    pr vp r₁ r₂ fit a₁ a₂ sec ch ch' ne
  obtain ⟨_,_,_,h₁,f⟩ := r₁.pay
  obtain ⟨_,_,_,h₂,g⟩ := r₂.pay
  have cut := PrefixCuts.project r₁ r₂ a₁ a₂ sec u.reg.bar fit pr (h₁.toPrepared.twin h₂.toPrepared) ch ch'
  obtain ⟨order,sd⟩ := cut.lower ne
  obtain ⟨s,hs,start⟩ := cut.first
  exact retained u h₁.toPrepared h₂.toPrepared f g order sd m.1 sm fee vp
    (by norm_num) (by positivity) l hs start

end
end CoulombR12.CutDetails
