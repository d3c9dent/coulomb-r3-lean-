import CoulombR12.ForceTree.Result
import CoulombR12.CoarseDetails.Remainder

/-! A single admitting tree history yields both the derivative primitive estimate and the maximum over vertices of the signed-time supremum. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.SignedAccuracy
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph ForceTree
set_option synthInstance.maxSize 8192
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
    (lim : Limits F A r₁ u₀ Λ C M₁ M K L n)
    (field : b.B = Window.canonical F.toDensity)

variable (data : History F S r₁ u₀ Λ c d D m M₁ M K L full b J σ p hn hc x)
    (root : Root B (pulses b C n J match₀) σ p)

include lim field data root in
theorem roughaccurate :
    let g := (pulses b C n J match₀).forces p
    let f := b.change g
    (∀ v : V, ∀ t ∈ Icc 0 B.t₁,
      ‖∫ r in (0:ℝ)..t, deriv (B.v (σ v)) r - F.base.E r (B.x (σ v) r) - g.force v r‖ ≤
        (2 + 2*bulkK0 r₁.β)*(n:ℝ)^(-(1/8:ℝ))) ∧
    (Finset.univ.sup' ⟨b.root,Finset.mem_univ _⟩ fun v =>
      ⨆ t : Icc (-a) B.t₁, ‖(Primitive.phase B (σ v) t).1-(f.run p v t).1‖ +
        ‖(Primitive.phase B (σ v) t).2-(f.run p v t).2‖) ≤ (n:ℝ)^(-(1/10:ℝ)) := by
  dsimp only
  obtain ⟨d,z,h,t⟩ := data.stopped
  have q := lim.facts h data.start data.delta t
  obtain ⟨g,_,_⟩ := measures (match₀:=match₀) h q data.layout data.measured data.pins
    lim.ready lim.length
  have acc := lim.main.1 h data.start data.delta t
  obtain ⟨t₀,time,_⟩ := root.exact
  let _ : Nonempty (Icc (-a) B.t₁) := ⟨⟨t₀,time⟩⟩
  refine ⟨fun v t ht => CoarseDetails.remainder h acc (force data.layout match₀ g v) ht,?_⟩
  have proof := ForceTree.result lim field data root (ε:=Comparison.error n) (.inl ⟨rfl,rfl⟩)
  refine Finset.sup'_le _ _ (fun y _ => ciSup_le (fun r => ?_))
  simpa only [Comparison.error,show (0.1:ℝ) = 1/10 by norm_num] using proof.dyn.whole y r r.property

end
end CoulombR12.SignedAccuracy
