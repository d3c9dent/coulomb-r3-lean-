import CoulombR12.Short.Ordinary

/-! Both comparisons give the same fixed-subtree gain. The output for an ordered family is stable on every compact restriction. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Short
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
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
variable {q : Sym2 V} {J : SimpleGraph V}
    (plan : Uniform F S A r₁ u₀ c d D m C L R M K r₀ n)

def Charged (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (c d D : ℝ) (m : ℕ)
    (U : Frame.Pulses b C n) (v y : V) (L R M r₀ : ℝ)
    (ν : V → Measure RoughPin) (μ : V → Measure R3) (E : Set (V → RoughPin)) :=
  (∀ i, b.free s(v,y) i → ν i ≤ major M r₀ n • FreePin.ref a T R (μ i)) ∧
  ((U.interiorLaw ν s(v,y) ∧ Realized F S r₁ u₀ c d D m U v y L R E) ∨
    Quiet F S r₁ u₀ c d D m U v y L R E)

variable (f : b.B = Window.canonical F.toDensity)
    (ne : v ≠ y) (no : ¬ b.G.Adj v y) (k : chordCycleLen b.G s(v,y) ≤ 300)
variable (mass : ∀ i, ν i univ ≤ ENNReal.ofReal K)
    (g : Charged F S r₁ u₀ c d D m U v y L R M r₀ ν μ E)

namespace Charged
include plan f ne no k mass g

theorem payable : b.Payable ν E s(v,y) n := by
  rcases g with ⟨dom,⟨rot,real⟩|quiet⟩
  · exact real.payable plan f ne no k mass dom rot
  exact quiet.payable plan f ne no k mass dom

theorem fixed
    (me : MeasurableSet E)
    (active : V → Prop) [DecidablePred active] (avoid : ∀ i, b.free s(v,y) i → active i)
    (fixed : {i // ¬active i} → RoughPin) :
    Measure.pi (fun i : Subtype active => ν i.val) (roughPinSection active fixed E) ≤
      ENNReal.ofReal (gain n) * ENNReal.ofReal K^Fintype.card V := by
  rcases g with ⟨dom,⟨rot,real⟩|quiet⟩
  · exact real.fixed plan f ne no k mass dom rot me active avoid fixed
  exact quiet.fixed plan f ne no k mass dom me active avoid fixed

end Charged

end
end CoulombR12.Short
