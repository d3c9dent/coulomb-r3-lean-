import CoulombR12.ForceTree.Force

/-! Use the measured root at its actual anchor, including when the anchor depends on all the pins. -/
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
variable (lay : Layout l B u₀ b J σ) (match₀ : Matching J)
    (times : Measured b J hn hc σ p M)
    (val₀ : Primitive.Valid b B σ p D) (prep : Rays.Ready F A r₁ u₀ Λ M C n)
    (len : a = u₀.Tbar)
variable {anchor : (V → RoughPin) → Icc (-a) T} {z₀ : PhasePoint}
    (field : b.B = Window.canonical F.toDensity)
    (date : (anchor p).val ≤ B.t₁) (base : z₀ = phase B (σ b.root) (anchor p))

def actual (U : Frame.Pulses b C n) (anchor : (V → RoughPin) → Icc (-a) T)
    (p : V → RoughPin) (z : PhasePoint) :=
  (Short.based b (Short.toZero U anchor p z)).change (U.forces p)

include lay field date base val₀ in
theorem play (d : prediction b J B σ p C) :
    Play l B F u₀ (actual (pulses b C n J match₀) anchor p z₀) σ p C D (anchor p) :=
  ⟨field,val₀,force lay match₀ d,⟨(anchor p).property.1,date⟩,
    (anchor_reset _ anchor p z₀).trans base⟩

def Scale (b : Frame V a T) (hn : 3 ≤ n) (hc : B.cls = fun _ => 0)
    (σ : V → Fin n) (p : V → RoughPin) (U : Frame.Pulses b C n) :=
  ∀ i j, b.edge i j → U.H.Adj i j →
    U.Q j (p j) = (labels hn hc s(σ i,σ j)).hatQ (p j).1

include h lay facts times val₀ prep len in
theorem measures : prediction b J B σ p C ∧
    (∀ v, p v ∈ (pulses b C n J match₀).valid v) ∧
    Scale b hn hc σ p (pulses b C n J match₀) := by
  have r (v y) (e : b.edge v y) (j : J.Adj v y) :=
    generate h facts lay times val₀ prep len e j
  have q : prediction b J B σ p C := fun v y e j => (r v y e j).1
  exact ⟨q,accepted match₀ h.setup.size q,fun i j e f => (r i j e f).2⟩

end
end CoulombR12.ForceTree
