import CoulombR12.Integrals.Cuts

/-! Packages the physical assumptions apart from the laws used to bound the volume. The root datum is an absolute phase at the measurable anchor. -/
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
variable {Q₀ : Finset (Sym2 V)} {u₁ : PhasePoint} {K₀ K₁ r₃ : ℝ}
    {active : V → Prop} [DecidablePred active]

structure Sample (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (Λ : Finset ℝ)
    (c d D : ℝ) (m : ℕ) (M₁ M K L : ℝ)
    (b : Frame V a T) (J J₂ : SimpleGraph V) (Q Q₀ : Finset (Sym2 V))
    (anchor : (V → RoughPin) → Icc (-a) T) (p : V → RoughPin) (u₁ : PhasePoint)
    (hn : 3 ≤ n) (hc : B.cls = fun _ => 0) (x : Free n) (σ : V → Fin n) : Prop where
  both : Both F S r₁ u₀ Λ c d D m M₁ M K L b J J₂ σ p hn hc x
  dummy : p b.root = 0
  date : (anchor p).val ≤ B.t₁
  root : u₁ = phase B (σ b.root) (anchor p)
  tested : ∀ v y, s(v,y) ∈ Q → Chord F u₀ hn hc b σ v y
  short : ∀ v y, s(v,y) ∈ Q₀ → ∃ d₂, ShortPath F u₀ hn hc b σ p v y d₂

def Witnesses (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (Λ : Finset ℝ)
    (c d D : ℝ) (m : ℕ) (M₁ M K L : ℝ) (n : ℕ)
    (b : Frame V a T) (J J₂ : SimpleGraph V) (Q Q₀ : Finset (Sym2 V))
    (anchor : (V → RoughPin) → Icc (-a) T)
    (Z₀ : Set ((V → RoughPin) × PhasePoint)) :=
  ∀ p z, (p,z) ∈ Z₀ → ∃ (B : GroupSystem n) (hn : 3 ≤ n)
    (hc : B.cls = fun _ => 0) (x : Free n) (σ : V → Fin n),
    Sample F S r₁ u₀ Λ c d D m M₁ M K L b J J₂ Q Q₀ anchor p z hn hc x σ

variable (s₁ : Sample F S r₁ u₀ Λ c d D m M₁ M K L b J J₂ Q Q₀ anchor p u₁ hn hc x σ)

namespace Sample
include s₁

lemma reset (U : Frame.Pulses b C n)
    (eq : Short.toZero U anchor p u₁ = z₀) :
    Root B (Short.lift U z₀) σ p := by
  refine ⟨anchor p,s₁.date,?_⟩
  rw [s₁.root] at eq
  exact eq.symm

lemma fine : Both F S r₁ u₀ Λ c d D m M₁ M K L (Short.based b z₀) J J₂ σ p hn hc x := by
  have g := s₁.both.all
  have u := s₁.both.upper
  exact ⟨⟨g.start,g.core,g.delta,g.stopped,⟨g.layout.inj,g.layout.fit,g.layout.kept,g.layout.all⟩,
    g.measured,g.pins,g.tracks⟩,⟨u.inj,u.fit,u.kept,u.all⟩⟩

end Sample

end
end CoulombR12.Integrals
