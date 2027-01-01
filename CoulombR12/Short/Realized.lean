import CoulombR12.Short.Input

/-! Histories, labelled injections and stopping times may differ on every fiber. The projected inequality only uses sparsity for a nonempty event. -/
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

def Realized (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (c d D : ℝ) (m : ℕ)
    (U : Frame.Pulses b C n) (v y : V) (L R : ℝ) (E : Set (V → RoughPin)) :=
  ∀ p ∈ E, ∃ (B : GroupSystem n) (hn : 3 ≤ n) (hc : B.cls = fun _ => 0)
    (x : Free n) (σ : V → Fin n), Admitted F S r₁ u₀ c d D m hn hc x ∧
      Incident F u₀ hn hc x U σ p v y L R

variable (f : b.B = Window.canonical F.toDensity)
    (ne : v ≠ y) (no : ¬ b.G.Adj v y) (k : chordCycleLen b.G s(v,y) ≤ 300)
    (real : Realized F S r₁ u₀ c d D m U v y L R E)

namespace Realized
include real k

theorem sparse (event : E.Nonempty) : b.Sparse U.H s(v,y) := by
  obtain ⟨p,h⟩ := event
  obtain ⟨_,_,_,_,_,a,g⟩ := real p h
  exact g.sparse k a

include plan f ne no in
theorem stories : U.stories (plan.check.gate m) s(v,y) E v y L R (cell T F.C) (slope A) := by
  intro p hp
  obtain ⟨B,hn,hc,x,σ,a,g⟩ := real p hp
  obtain ⟨_,_,_,h,t⟩ := a.stopped
  obtain ⟨l,r⟩ := b.ends ne no
  exact ⟨B.t₁,(g.evidence k ne h).story plan.check h (plan.controls h a.start a.delta t)
    f plan.representations a.core plan.cap plan.width l r⟩

end Realized

omit [∀ i, IsFiniteMeasure (ν i)] in
lemma empty : b.Payable ν ∅ q N := by
  intro S sub _ y
  have h : S = ∅ := subset_empty_iff.mp sub
  simp [h,Tree.extend,roughPinSection]

end
end CoulombR12.Short
