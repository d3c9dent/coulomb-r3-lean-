import CoulombR12.Short.Uniform

/-! The physical inputs of the hard comparison. Neither a strict launch test nor sparsity nor a bound on the auxiliary visiting set is assumed. -/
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
    (u : Uniform F S A r₁ u₀ c d D m C L R M K r₀ n)

structure Admitted (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (c d D : ℝ) (m : ℕ) (hn : 3 ≤ n)
    (hc : B.cls = fun _ => 0) (x : Free n) : Prop where
  start : Graph.Start F.base r₁ r₁.c u₀.ψ (trial F.extended n) x.val
  core : ∀ i, x.val i ∈ Initial.inner F S n
  delta : r₁.δ' ≤ r₁.p.deltaStar
  stopped : ∃ D₀ Z Λ, Stopped F r₁ u₀ D₀ Z Λ (monitor F S c d D m n) hn hc x ∧
    Graph.Terminal r₁ D₀ Z n

structure Incident (F : FlowData a T) (u₀ : Graph.Settings) (hn : 3 ≤ n)
    (hc : B.cls = fun _ => 0) (x : Free n) (U : Frame.Pulses b C n)
    (σ : V → Fin n) (p : V → RoughPin) (v y : V) (L R : ℝ) : Prop where
  trace : Incidence.Trace F u₀ hn hc x b U.H σ s(v,y)
  huge : ∃ i ∈ b.inside s(v,y), ∃ j, U.H.Adj i j ∧ Incidence.Huge F u₀ hn hc s(σ i,σ j)
  chord : (n:ℝ)^(-Monitor.α₀) ≤ Graph.values F.base u₀ (labels hn hc) s(σ v,σ y)
  accuracy : ∀ i ∈ b.inside s(v,y), ∀ t ∈ Icc 0 B.t₁,
    dist ((b.change (U.forces p)).run p i t) (history B t (σ i)) ≤ error n
  speed : ∀ i ∈ b.inside s(v,y), (b.change (U.forces p)).Bound p i L
  pins : ∀ i, b.free s(v,y) i → p i ∈ U.valid i ∧ Frame.valid a T R (p i) ∧
    (p i).1 ≤ B.t₁ ∧ ‖(p i).2.1‖ ≤ Jump.width C n ∧
    (b.ordinary U.H i → Bridge C n (p i))
  scale : ∀ i j, b.edge i j → U.H.Adj i j → b.free s(v,y) j →
    U.Q j (p j) ≤ (labels hn hc s(σ i,σ j)).hatQ (p j).1

variable (a₁ : Admitted F S r₁ u₀ c d D m hn hc x)
    (g : Incident F u₀ hn hc x U σ p v y L R)

namespace Incident
include g

lemma sparse (k : chordCycleLen b.G s(v,y) ≤ 300)
    (a₁ : Admitted F S r₁ u₀ c d D m hn hc x) : b.Sparse U.H s(v,y) := by
  obtain ⟨_,_,_,h,t⟩ := a₁.stopped
  exact g.trace.sparse h a₁.delta t k

lemma evidence (k : chordCycleLen b.G s(v,y) ≤ 300) (ne : v ≠ y)
    (h : Stopped F r₁ u₀ D₀ Z Λ (monitor F S c d D m n) hn hc x) :
    Evidence F u₀ hn hc U σ p v y L R := by
  obtain ⟨i,l,j,e,r⟩ := g.huge
  refine ⟨g.trace.injective.ne ne,g.chord,g.trace.strict h k l e r,
    g.accuracy,g.speed,g.pins,?_⟩
  intro i j a f m
  refine ⟨labels hn hc s(σ i,σ j),labels_spec hn hc _
    (by simpa using g.trace.injective.ne f.ne),?_,g.scale i j a f m⟩
  unfold strongPin
  rw [h.setup.size]
  exact g.trace.hard (b.inside_parent a m) f

end Incident

end
end CoulombR12.Short
