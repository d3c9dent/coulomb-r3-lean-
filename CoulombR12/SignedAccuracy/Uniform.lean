import CoulombR12.SignedAccuracy.Joint

/-! A uniform tail for all admissible trees and measurement records, with the original order of constants. -/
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

theorem uniform (F : FlowData a T) (A : Calibration F.base)
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings)
    (supply : A.Supply.{0} r₁.β) (len : a = u₀.Tbar)
    (sm : 100*u₀.ψ ≤ 1/3) (eps : A.tol ≤ u₀.ε)
    (pos : ∀ x ∈ Λ, 0 < x) (cen : 0 ≤ M₁) :
    ∀ᶠ C : ℝ in atTop, ∀ (M K L : ℝ), 0 ≤ K → 0 ≤ L →
      ∀ᶠ n : ℕ in atTop, ∀ {B : GroupSystem n} {hn : 3 ≤ n}
        {hc : B.cls = fun _ => 0} {x : Free n} {W : Weights}
        {S : Threshold W (Initial.law F.extended)} {c d D : ℝ} {m : ℕ}
        {V : Type u} [Fintype V] [DecidableEq V] {p : V → RoughPin} {b : Frame V a T}
        {J : SimpleGraph V} {match₀ : Matching J} {σ : V → Fin n},
        b.B = Window.canonical F.toDensity →
        History F S r₁ u₀ Λ c d D m M₁ M K L full b J σ p hn hc x →
        Root B (pulses b C n J match₀) σ p →
        let g := (pulses b C n J match₀).forces p
        let f := b.change g
        (∀ v : V, ∀ t ∈ Icc 0 B.t₁,
          ‖∫ r in (0:ℝ)..t, deriv (B.v (σ v)) r - F.base.E r (B.x (σ v) r) - g.force v r‖ ≤
            (2 + 2*bulkK0 r₁.β)*(n:ℝ)^(-(1/8:ℝ))) ∧
        (Finset.univ.sup' ⟨b.root,Finset.mem_univ _⟩ fun v =>
          ⨆ t : Icc (-a) B.t₁, ‖(Primitive.phase B (σ v) t).1-(f.run p v t).1‖ +
            ‖(Primitive.phase B (σ v) t).2-(f.run p v t).2‖) ≤ (n:ℝ)^(-(1/10:ℝ)) := by
  filter_upwards [ForceTree.limits F A r₁ u₀ supply len sm eps pos cen] with C large M K L k l
  filter_upwards [large M K L k l] with n limit
  intro B hn hc x W S c d D m V inst dec p b J match₀ σ field data root
  exact roughaccurate limit field data root

end
end CoulombR12.SignedAccuracy
