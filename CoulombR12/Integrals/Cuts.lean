import CoulombR12.ForceTree.Domain
import CoulombR12.ForceTree.Paths

/-! Use the full and extreme-edge sets of the same history. Decide which vertex sets meet an extreme edge before integrating any pins. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Integrals
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe
open Exceptional hiding high
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]
open Comparison
open CoulombR3.Section3.TreeVolume
variable {J : SimpleGraph V} {q : Sym2 V} {f : RoughPin} {V₀ : Set PhasePoint}
    {r₂ : ℕ} {v₀ : PhasePoint}
variable {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
    (facts : Facts A r₁ u₀ B) (strong : strongPin B T u₀ e)
open Rays Primitive
variable {ρ τ : ℝ}
variable {l : Level} {g : ℝ → R3}
variable {k : Fin n} (delta : r₁.δ' ≤ r₁.p.deltaStar) (term : Graph.Terminal r₁ D₀ Z n)
    (inj : Injective σ)
variable {ε M₁ D₁ : ℝ} {Q : Finset (Sym2 V)} {z₀ : PhasePoint}
    {anchor : (V → RoughPin) → Icc (-a) T} {Z₀ : Set ((V → RoughPin) × PhasePoint)}
    {match₀ : Matching J}
variable {τ₀ d₂ R₁ H₀ : ℝ} {flag : Bool} {tag : Sym2 V → Bool}
    (lim : ForceTree.Limits F A r₁ u₀ Λ C M₁ M K L n)
    (field : b.B = Window.canonical F.toDensity)
open ForceTree
variable {J₂ : SimpleGraph V} {hJ : Matching J} {h₂ : Matching J₂}
    {M₀ : ℕ} {B₀ P₀ : ℝ} {mode : Option Bool}

def Touch (b : Frame V a T) (J₂ : SimpleGraph V) (q : Sym2 V) :=
  ∃ i ∈ b.inside q, ∃ j, J₂.Adj i j

def tags (b : Frame V a T) (J₂ : SimpleGraph V) (q : Sym2 V) := decide (Touch b J₂ q)

structure Both (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (Λ : Finset ℝ)
    (c d D : ℝ) (m : ℕ) (M₁ M K L : ℝ)
    (b : Frame V a T) (J J₂ : SimpleGraph V) (σ : V → Fin n) (p : V → RoughPin)
    (hn : 3 ≤ n) (hc : B.cls = fun _ => 0) (x : Free n) : Prop where
  all : History F S r₁ u₀ Λ c d D m M₁ M K L full b J σ p hn hc x
  upper : Layout reduced B u₀ b J₂ σ

variable (q₁ : Both F S r₁ u₀ Λ c d D m M₁ M K L b J J₂ σ p hn hc x)

theorem no_touch (e : ¬ Touch b J₂ q) : b.quiet J₂ q :=
  fun i m j t => e ⟨i,m,j,t⟩

namespace Both
include q₁

lemma sub : J₂ ≤ J := by
  intro i j e
  obtain ⟨_,_,h,_⟩ := q₁.all.stopped
  obtain ⟨k,a,r⟩ := q₁.all.layout.all i (σ j) (q₁.upper.inj.ne e.ne) (lower h (q₁.upper.kept e))
  exact q₁.upper.inj r ▸ a

lemma upperHistory : History F S r₁ u₀ Λ c d D m M₁ M K L reduced b J₂ σ p hn hc x :=
  ⟨q₁.all.start,q₁.all.core,q₁.all.delta,q₁.all.stopped,q₁.upper,
    fun v y e j => q₁.all.measured v y e (q₁.sub j),q₁.all.pins,q₁.all.tracks⟩

theorem hot (e : Touch b J₂ q) : Hot B u₀ b σ q := by
  obtain ⟨i,m,j,p⟩ := e
  exact ⟨i,m,σ j,q₁.upper.inj.ne p.ne,q₁.upper.kept p⟩

theorem matching : Matching J ∧ Matching J₂ := by
  obtain ⟨_,_,h,t⟩ := q₁.all.stopped
  exact ⟨Layout.matching h q₁.all.delta t q₁.all.layout,Layout.matching h q₁.all.delta t q₁.upper⟩

end Both

end
end CoulombR12.Integrals
