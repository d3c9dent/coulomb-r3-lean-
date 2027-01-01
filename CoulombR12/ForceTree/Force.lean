import CoulombR12.ForceTree.Edge

/-! Identify every incident force, including the opposite orientation at a parent and the zero force at unmatched vertices. -/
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

include lay in
theorem force (d : prediction b J B σ p C) (v : V) :
    Signal l B a T C u₀ (σ v) (((pulses b C n J match₀).forces p).force v) := by
  by_cases e : ∃ y, J.Adj v y
  · obtain ⟨y,k⟩ := e
    have m := lay.complete match₀ k
    rcases outward (lay.fit k) with up|down
    · refine .inr ⟨σ y,Kick.flip (p y),lay.inj.ne k.ne,lay.kept k,
        (d _ _ up k).flip,?_,m⟩
      rw [Kick.flip_force]
      exact (signs match₀ up k p C (n:=n)).1
    exact .inr ⟨σ y,p v,lay.inj.ne k.ne,lay.kept k,d _ _ down k.symm,
      (signs match₀ down k.symm p C).2,m⟩
  refine .inl ⟨b.force_zero (pulses b C n J match₀) (fun y h => e ⟨y,h⟩) p,?_⟩
  intro i ne gt
  obtain ⟨y,k,_⟩ := lay.all v i ne gt
  exact e ⟨y,k⟩

end
end CoulombR12.ForceTree
