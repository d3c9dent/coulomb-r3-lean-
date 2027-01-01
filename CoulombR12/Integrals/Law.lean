import CoulombR12.Integrals.Sample

/-! Single-pin assumptions on only the integrated non-root variables. The logarithmic density and the rotation invariance are kept separate. -/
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

def Laws (b : Frame V a T) (J : SimpleGraph V) (active : V → Prop) (C K₀ r₀ : ℝ)
    (F : FlowData a T) (n : ℕ) (ν : V → Measure RoughPin)
    (μ : V → Measure R3) :=
  ∀ i, active i → 0 < b.G.dist b.root i →
    ν i ≤ major K₀ r₀ n • FreePin.ref a T (window F C) (μ i) ∧
    (∀ o, roughChild b.G b.tree b.root J o i →
      Jump.invariant (roughInteriorLaw (roughDelta n) T (ν i)))

variable (laws : Laws b J active C K₀ r₀ F n ν μ)

namespace Laws
include laws
omit [∀ i, IsFiniteMeasure (ν i)] [∀ i, IsProbabilityMeasure (μ i)] [DecidablePred active] in
lemma upper (use₀ : ∀ i, b.free q i → active i) :
    ∀ i, b.free q i → ν i ≤ major K₀ r₀ n • FreePin.ref a T (window F C) (μ i) := by
  rintro i f
  obtain ⟨_,t,_⟩ := (show b.free q i from f)
  exact (laws i (use₀ i f) t).1

omit [∀ i, IsFiniteMeasure (ν i)] [∀ i, IsProbabilityMeasure (μ i)] [DecidablePred active] in
lemma symmetry (hJ : Matching J) (use₀ : ∀ i, b.free q i → active i) :
    (pulses b C n J hJ).interiorLaw ν q := by
  intro i j h f
  exact (laws j (use₀ j f) h.choose).2 i h

omit [∀ i, IsFiniteMeasure (ν i)] [∀ i, IsProbabilityMeasure (μ i)] [DecidablePred active] in
lemma density (hJ : Matching J) :
    ∀ i, active i → Short.DensityBound (pulses b C n J hJ) (window F C) K₀ r₀ ν μ i :=
  fun i v h _ => (laws i v h).1

end Laws

end
end CoulombR12.Integrals
