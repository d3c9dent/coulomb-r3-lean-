import CoulombR12.Integrals.Base

/-! Bound the root and all comparison vertices for the two choices of the common graph. -/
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
variable (q₁ : Both F S r₁ u₀ Λ c d D m M₁ M K L b J J₂ σ p hn hc x)
    (s₁ : Sample F S r₁ u₀ Λ c d D m M₁ M K L b J J₂ Q Q₀ anchor p u₁ hn hc x σ)
    (w : Witnesses F S r₁ u₀ Λ c d D m M₁ M K L n b J J₂ Q Q₀ anchor Z₀)

namespace Witnesses
include w

theorem matching (ne : Z₀.Nonempty) : Matching J ∧ Matching J₂ := by
  obtain ⟨⟨p,z⟩,e⟩ := ne
  obtain ⟨_,_,_,_,_,s⟩ := w p z e
  exact s.both.matching

include lim field

theorem main (j : Matching J) (p : V → RoughPin) (z : PhasePoint) (e : (p,z) ∈ Z₀) :
    Short.toZero (pulses b C n J j) anchor p z ∈ region F C := by
  obtain ⟨_,_,_,_,_,s⟩ := w p z e
  exact s.bounded lim field (l:=full) (ε:=error n) (.inl ⟨rfl,rfl⟩) j s.fine.all

theorem upper (j : Matching J₂) (p : V → RoughPin) (z : PhasePoint) (e : (p,z) ∈ Z₀) :
    Short.toZero (pulses b C n J₂ j) anchor p z ∈ region F C := by
  obtain ⟨_,_,_,_,_,s⟩ := w p z e
  exact s.bounded lim field (l:=reduced) (ε:=Route.coarse n) (.inr ⟨rfl,rfl⟩) j
    s.fine.upperHistory

theorem long (j : Matching J) (z : PhasePoint)
    (p : V → RoughPin) (e : p ∈ Short.fiber (pulses b C n J j) anchor Z₀ z) :
    let U := Short.lift (pulses b C n J j) z
    (∀ i, Short.Support U (region F C) (window F C) p i) ∧
      Short.Dynamics U Q p (Primitive.cap F C) := by
  let U := pulses b C n J j
  obtain ⟨B,hn,hc,x,σ,s⟩ := w p (Short.toAnchor U anchor p z) e
  have r : Root B (pulses (Short.based b z) C n J j) σ p := s.back U rfl
  have v := (s.fine (z₀:=z)).all
  exact ⟨supported lim field r v s.dummy,
    dynamics lim field r v (fun _ _ h => s.tests h z)⟩
end Witnesses

end
end CoulombR12.Integrals
