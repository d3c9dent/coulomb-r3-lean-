import CoulombR12.ForceTree.Threshold

/-! Admitting data used for the two comparisons. The absolute root measurement is transported to zero by the incident force at that root. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ForceTree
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
    (lim : Limits F A r₁ u₀ Λ C M₁ M K L n)
    (field : b.B = Window.canonical F.toDensity)

def driftFee (L N : ℝ) := L*price full N

structure History (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (Λ : Finset ℝ)
    (c d D : ℝ) (m : ℕ) (M₁ M K L : ℝ) (l : Level)
    (b : Frame V a T) (J : SimpleGraph V) (σ : V → Fin n) (p : V → RoughPin)
    (hn : 3 ≤ n) (hc : B.cls = fun _ => 0) (x : Free n) : Prop where
  start : Graph.Start F.base r₁ r₁.c u₀.ψ (trial F.extended n) x.val
  core : ∀ i, x.val i ∈ Initial.inner F S n
  delta : r₁.δ' ≤ r₁.p.deltaStar
  stopped : ∃ D₀ Z, Stopped F r₁ u₀ D₀ Z Λ (monitor F S c d D m n) hn hc x ∧
    Graph.Terminal r₁ D₀ Z n
  layout : Layout l B u₀ b J σ
  measured : Measured b J hn hc σ p M₁
  pins : Primitive.Valid b B σ p (driftFee L n)
  tracks : Tracks b p M (K*Real.log n)

def Root (B : GroupSystem n) (U : Frame.Pulses b C n)
    (σ : V → Fin n) (p : V → RoughPin) :=
  ∃ t : Icc (-a) T, t.val ≤ B.t₁ ∧ b.α b.root =
    (b.B.flow t.property ((U.forces p).integrable b.root)).atPhase (phase B (σ b.root) t) 0

variable (data : History F S r₁ u₀ Λ c d D m M₁ M K L l b J σ p hn hc x)

include data in
theorem History.admitted : Short.Admitted F S r₁ u₀ c d D m hn hc x := by
  obtain ⟨d,z,h,t⟩ := data.stopped
  exact ⟨data.start,data.core,data.delta,d,z,Λ,h,t⟩

theorem Root.exact (r : Root B U σ p) :
    ∃ t ∈ Icc (-a) B.t₁, (b.change (U.forces p)).run p b.root t =
      phase B (σ b.root) t := by
  obtain ⟨t,m,q⟩ := r
  refine ⟨t,⟨t.property.1,m⟩,?_⟩
  let e := b.change (U.forces p)
  change (b.B.flow b.reg.origin ((U.forces p).integrable b.root)).atPhase
    (e.initial p e.root) t = _
  rw [anchor_initial]
  change (b.B.flow b.reg.origin ((U.forces p).integrable b.root)).atPhase (b.α b.root) t = _
  rw [q,b.B.flow_restart t.property b.reg.origin t.property,
    (b.B.flow t.property _).initial t.property]

end
end CoulombR12.ForceTree
