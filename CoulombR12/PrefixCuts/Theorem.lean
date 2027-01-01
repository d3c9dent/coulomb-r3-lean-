import CoulombR12.PrefixCuts.Sections

/-! Parent diameter and independent-flight comparison on successive sections of physical prefixes. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PrefixCuts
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

open Restore (Duo Light keeps expense Side Route Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent child : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open Cuts (exponent)
open Successive
open PrefixVolume (Presented)
open FixedCoordinates (Prepared)
set_option maxRecDepth 4096

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ t'₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
variable (r₁ : Presented w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ t₀ U Y₀ P)
    (r₂ : Presented w cal₀ A Λ β d M ε D Z k b i q₀ m o v₂ t'₀ U Y₀ Q)


variable (a₁ : Related α root use v₁ (scene q₀ i v₁ t₀ U Y₀) (boxScaleP0 n v) P y₁)
    (a₂ : Related α root use v₂ (scene q₀ i v₂ t'₀ U Y₀) (boxScaleP0 n v) Q y₂)

/-- Lemma cut:cut. The power is 3 times the neighbour exponent plus
5 times the bridge exponent. A single frozen initial phase suffices
even when the other measurement time is past this history's endpoint. -/
theorem lemma_cut (supply : cal.Supply.{0} w.β) (p : Scales.Tiny w ε)
    (curv : Restore.Curvature B) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ k b : ℕ,
    ∀ {Λ : Finset ℝ} {d : ℝ}, Dates.Slots w Λ d →
    ∀ᶠ M : ℝ in atTop, ∀ A : Graph.Settings, ExteriorBounds.Regime w cal A →
    ∀ β : ℝ, 0 < β → ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ᶠ n : ℕ in atTop,
      Sections w cal A Λ β d M ε D Z C₀ k b n := by
  filter_upwards [FixedCoordinates.uniform supply p] with Z stage D dp k b Λ d sl
  filter_upwards [stage D dp k sl] with M m A h β bp C₀ cp
  have e : Scales.maximum w ≤ exponent A := (Scales.first_upper w 0 0).trans
    (by unfold exponent; linarith only [h.fine,A.pp])
  have g : w.γ < exponent A := by unfold exponent; linarith only [h.gamma,A.pp]
  filter_upwards [m.2 A h β bp,BridgeEstimates.available w cal A Λ d M ε D Z g bp,Restore.extra cal h.fine,
    ExteriorBounds.eventually_thresh cal w A,Restore.small w cal M Z k (buffer w b) dp,
    tendsto_natCast_atTop_atTop.eventually
      (Cuts.limit w cal A (Restore.finalCost w B Z k (buffer w b) 8 (2*C₀)))]
    with n data reg x t sm fee
  have u : BridgeEstimates.Bounds p cal A Λ β M (Outer.constant cal A M) d D Z (exponent A) k n :=
    ⟨curv,h,data.2,e,g,reg,x,t⟩
  intro P Q hn hc hc' H i q mode o v₁ v₂ t₀ t'₀ U Y₀ root v α use S y₁ y₂ L j β₁ h₁ h₂ permit stable vp fit a₁ a₂ rem
  exact sections data.2 data.1 h.fine (estimates u sm fee m.1 cp) h₁ h₂ permit stable vp fit a₁ a₂ rem

theorem classical_cut (F : FlowData a σ) (p : Scales.Tiny w ε) :
    ∃ cal : Calibration F.base, cal.Supply.{0} w.β ∧
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ k b : ℕ,
    ∀ {Λ : Finset ℝ} {d : ℝ}, Dates.Slots w Λ d →
    ∀ᶠ M : ℝ in atTop, ∀ A : Graph.Settings, ExteriorBounds.Regime w cal A →
    ∀ β : ℝ, 0 < β → ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ᶠ n : ℕ in atTop,
      Sections w cal A Λ β d M ε D Z C₀ k b n := by
  obtain ⟨cal,supply⟩ := Calibration.exists_uniform.{0} F.base w.β
  exact ⟨cal,supply,lemma_cut supply p (Restore.curvature F)⟩

end
end CoulombR12.PrefixCuts
