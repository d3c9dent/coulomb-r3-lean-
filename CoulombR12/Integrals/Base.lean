import CoulombR12.Integrals.Sample

/-! Rebase at the actual phase at zero for either incident force. The root region is independent of the pin data and the choice of cut. -/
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

namespace Sample
include s₁

lemma small (e : s(v,y) ∈ Q₀) (z : PhasePoint) :
    ∃ d₂, ShortPath F u₀ hn hc (Short.based b z) σ p v y d₂ := by
  obtain ⟨d,t⟩ := s₁.short v y e
  exact ⟨d,⟨⟨t.ne,t.no,t.present⟩,t.cost,t.point⟩⟩

lemma tests (e : s(v,y) ∈ Q) (z : PhasePoint) :
    Chord F u₀ hn hc (Short.based b z) σ v y := by
  have m := s₁.tested v y e
  exact ⟨m.ne,m.no,m.present⟩

lemma back (U : Frame.Pulses b C n)
    (e : u₁ = Short.toAnchor U anchor p z₀) :
    Root B (Short.lift U z₀) σ p := by
  apply s₁.reset U
  rw [e,Short.invert]

include field lim in
theorem bounded (test : Cut l n ε) {J₀ : SimpleGraph V} (j : Matching J₀)
    (u : History F S r₁ u₀ Λ c d D m M₁ M K L l (Short.based b
      (Short.toZero (pulses b C n J₀ j) anchor p u₁)) J₀ σ p hn hc x) :
    Short.toZero (pulses b C n J₀ j) anchor p u₁ ∈ region F C := by
  let U := pulses b C n J₀ j
  let z := Short.toZero U anchor p u₁
  let b' := Short.based b z
  have a : Root B (pulses b' C n J₀ j) σ p := s₁.reset U rfl
  have r := (result (b:=b') lim field u a test).dyn.start b.root
  let w := b'.change ((pulses b' C n J₀ j).forces p)
  change ‖w.initial p w.root‖ ≤ _ at r
  rw [anchor_initial] at r
  exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact r)

end Sample

end
end CoulombR12.Integrals
