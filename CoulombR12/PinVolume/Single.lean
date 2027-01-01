import CoulombR12.PinVolume.Cost
import CoulombR12.Integrals.Exterior

/-! Single chord at a fixed root phase. All of the forcing contributions are retained when pins vary. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PinVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
open scoped Interval RealInnerProductSpace
open Short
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
    (plan : Short.Uniform F S A r₁ u₀ c d D m C L R M K r₀ n)
variable {paths : List (Sym2 V)} {Q : Finset (Sym2 V)} {r₂ : ℕ}
    {tag : Sym2 V → Bool} {flag : Bool}
    (f : b.B = Window.canonical F.toDensity)
    (mass : ∀ i, ν i univ ≤ ENNReal.ofReal K)
variable {V₀ : Set PhasePoint} {G₀ : SimpleGraph V} {v₀ : PhasePoint} {M₀ : ℕ}

set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable (vld : Estimates.{u} F S A r₁ u₀ c d D m C L R M K r₀ V₀ n)
    (root : b.α = fun _ => v₀) (ne : v ≠ y) (no : ¬b.G.Adj v y)
    (me : MeasurableSet E)

include vld f mass root ne no me

/-- The path is disjoint from the fixed subtree, or there are eight edges
outside it. Only in the case with fewer than eight exterior edges do we use
an admitting stopped history for a short chord. -/
theorem fixed (active : V → Prop) [DecidablePred active] (fixed : {i // ¬active i} → RoughPin)
    (closed : ∀ i, ¬active i → ∀ j ∈ (treePath b.G b.tree b.root i).support, ¬active j)
    (outside : 8 ≤ Integrals.count b v y active ∨ ∀ i, b.free s(v,y) i → active i)
    (dom : ∀ i, active i → DensityBound U R M r₀ ν μ i)
    (supp : ∀ p ∈ E, ∀ i, active i → Support U V₀ R p i)
    (dyn : ∀ p ∈ E, Dynamics U {s(v,y)} p L)
    (short : b.G.dist v y < 8 → Charged F S r₁ u₀ c d D m U v y L R M r₀ ν μ E) :
    Measure.pi (fun i : Subtype active => ν i.val) (roughPinSection active fixed E) ≤
      upper K n b.G.edgeFinset.card 1 := by
  obtain ⟨sz,p⟩ := size b ne
  refine (Short.fixed (b:=b) (U:=U) (μ:=μ) vld.paths f mass vld.single ne no root me
    active fixed ?_).trans (single_le vld.paths.free.cap vld.paths.free.large sz p)
  by_cases a : 8 ≤ Integrals.count b v y active
  · exact Or.inr ⟨closed,a,dom,supp,dyn⟩
  have o := outside.resolve_left a
  rw [Integrals.count_eq o] at a
  have z : chordCycleLen b.G s(v,y) ≤ 300 := by
    change b.G.dist v y+1 ≤ 300
    omega
  exact Or.inl ⟨z,o,short (by omega)⟩

theorem exterior (active : V → Prop) [DecidablePred active] (fixed : {i // ¬active i} → RoughPin)
    (closed : ∀ i, ¬active i → ∀ j ∈ (treePath b.G b.tree b.root i).support, ¬active j)
    (outside : 8 ≤ Integrals.count b v y active)
    (dom : ∀ i, active i → DensityBound U R M r₀ ν μ i)
    (supp : ∀ p ∈ E, ∀ i, active i → Support U V₀ R p i)
    (dyn : ∀ p ∈ E, Dynamics U {s(v,y)} p L) :
    Measure.pi (fun i : Subtype active => ν i.val) (roughPinSection active fixed E) ≤
      upper K n b.G.edgeFinset.card 1 := by
  obtain ⟨sz,p⟩ := size b ne
  exact (Short.fixed (b:=b) (U:=U) (μ:=μ) vld.paths f mass vld.single ne no root me
    active fixed (Or.inr ⟨closed,outside,dom,supp,dyn⟩)).trans
    (single_le vld.paths.free.cap vld.paths.free.large sz p)

theorem single
    (dom : ∀ i, DensityBound U R M r₀ ν μ i)
    (supp : ∀ p ∈ E, ∀ i, Support U V₀ R p i)
    (dyn : ∀ p ∈ E, Dynamics U {s(v,y)} p L)
    (short : b.G.dist v y < 8 → Charged F S r₁ u₀ c d D m U v y L R M r₀ ν μ E) :
    Measure.pi ν E ≤ upper K n b.G.edgeFinset.card 1 := by
  have a := fixed f mass vld root ne no me (fun _ => True) (fun _ => 0)
    (fun _ h => (h trivial).elim) (Or.inr (fun _ _ => trivial))
    (fun i _ => dom i) (fun p h i _ => supp p h i) dyn short
  rw [←roughPi_apply_fixed ν (fun _ => True) (fun _ => 0) me] at a
  simpa only [dite_true] using a

end
end CoulombR12.PinVolume
