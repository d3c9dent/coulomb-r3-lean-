import CoulombR12.PrefixCuts.Estimates
import CoulombR12.PrefixCuts.Subtree

/-! Compute the section from the prescribed order, including the tie rule and fixed specified subtrees. -/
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

/-- The data of a cut come from the two actual histories on this
section. There are no requirements on how these endpoints were chosen. -/
structure Input (w : Coordinates.Range) (cal : Calibration B)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z : ℝ) (k b i : ℕ)
    (q : Branch H) (m : Coordinates.Range.Mode H) (o : Bool) (v : Times q)
    (t₀ : H.verts → ℝ) (U : Set (Sym2 (Fin n))) (Y₀ : Set (Sym2 H.verts))
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) : Prop where
  physical : FixedCoordinates.Prefix w cal A Λ β ε D Z i H hn hc
  free : ExteriorResponse.Untriggered w B A (labels hn hc)
  branch : Ordering.Result w B A k i hn hc m q
  dates : ∃ t, TreeVolume.project q t = v ∧
    FixedCoordinates.Measurements w cal A M d Z k b i hn hc q.order t t₀ U Y₀ o

theorem Input.presented (a : Input w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ t₀ U Y₀ hn hc)
    (u : Response.Uniform p cal₀ A Λ M (Outer.constant cal₀ A M) d D Z k n)
    (read : FixedCoordinates.Ready w cal₀ A Λ β d M n) :
    Presented w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ t₀ U Y₀ P := by
  obtain ⟨t,q,r⟩ := a.dates
  have h : Prepared w cal₀ A Λ β d M ε D Z i H hn hc := ⟨a.physical,read a.physical.input.prior⟩
  exact ⟨hn,hc,t,⟨h,a.free⟩,a.branch,q,r.record h u⟩

def Sections (w : Coordinates.Range) (cal : Calibration B)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z C₀ : ℝ) (k b n : ℕ) :=
  ∀ {P Q : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {H : Full n} {i : ℕ} {q : Branch H} {m : Coordinates.Range.Mode H} {o : Bool}
    {v₁ v₂ : Times q} {t₀ t'₀ : H.verts → ℝ} {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)}
    {root : H.verts} {v : ℝ} {α : Orientation q} {use : Set (Ed q)} {S : Set (Ed q)}
    {y₁ y₂ : Phases (Ed q) × PhasePoint} {L : Volume.Shell q} {j : Ed q} {β₁ : ℝ},
    Input w cal A Λ β d M ε D Z k b i q m o v₁ t₀ U Y₀ hn hc →
    Input w cal A Λ β d M ε D Z k b i q m o v₂ t'₀ U Y₀ hn hc' →
    Ordering.Permit w B A β₁ k hn hc m →
    Anchored q i root (α.father j) (list q U S) (low q U S) v₁ v₂ t₀ t'₀ U Y₀ →
    Scales.maximum w ≤ v → Fits α use v₁ (scene q i v₁ t₀ U Y₀) →
    Related α root use v₁ (scene q i v₁ t₀ U Y₀) (boxScaleP0 n v) P y₁ →
    Related α root use v₂ (scene q i v₂ t'₀ U Y₀) (boxScaleP0 n v) Q y₂ →
    Remaining α U root m j S v C₀ v₁ v₂ y₁ y₂ →
    (∀ l ∈ S, ¬tagged U q l → Graph.enlarged B A (edge H hn hc l.val) P.t₁) →
    (∀ l ∈ S, ¬tagged U q l → Graph.enlarged B A (edge H hn hc' l.val) Q.t₁) →
    Volume.OnShell L U hn hc → Volume.OnShell L U hn hc' →
    Comparison w B A P Q (α.father j) 8 (2*C₀) v (L.speed j)

theorem sections (u : Response.Uniform p cal₀ A Λ M (Outer.constant cal₀ A M) d D Z k n)
    (read : FixedCoordinates.Ready w cal₀ A Λ β d M n) (tiny : w.p.nu < A.ψ/10^8)
    (m : Compared w cal₀ A Λ β d M ε D Z C₀ k b n) :
    Sections w cal₀ A Λ β d M ε D Z C₀ k b n := by
  intro P Q hn hc hc' H i q mode o v₁ v₂ t₀ t'₀ U Y₀ root v α use S y₁ y₂ L j β₁
    h₁ h₂ permit stable vp fit a₁ a₂ s ch ch' sh sh'
  have r₁ := h₁.presented u read
  have r₂ := h₂.presented u read
  apply m (j:=j) (L:=L) (hc:=hc) (hc':=hc') stable vp r₁ r₂ fit a₁ a₂
    (projection r₁ permit tiny s) _ _ sh sh' ((α.names j).trans Sym2.eq_swap)
  · rintro _ ⟨l,h,rfl,g⟩
    exact ch l h g
  · rintro _ ⟨l,h,rfl,g⟩
    exact ch' l h g

end
end CoulombR12.PrefixCuts
