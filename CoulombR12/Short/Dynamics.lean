import CoulombR12.Short.Ordered

/-! Interface for the long branch of packing. The signed trajectories here are the ones used for comparison on the full prefix. -/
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
variable {paths : List (Sym2 V)} {Q : Finset (Sym2 V)} {r₂ : ℕ}
    {tag : Sym2 V → Bool} {flag : Bool}
    (f : b.B = Window.canonical F.toDensity)
    (mass : ∀ i, ν i univ ≤ ENNReal.ofReal K)
variable {V₀ : Set PhasePoint} {G₀ : SimpleGraph V} {v₀ : PhasePoint} {M₀ : ℕ}

def Dynamics (U : Frame.Pulses b C n) (Q : Finset (Sym2 V)) (p : V → RoughPin)
    (L : ℝ) :=
  (∀ x, (b.change (U.forces p)).Bound p x L) ∧
  ∀ i j, s(i,j) ∈ Q → ∃ t ∈ Icc 0 T,
    ‖((b.change (U.forces p)).run p i t).1 - ((b.change (U.forces p)).run p j t).1‖ ≤
      Jump.width C n

def Support (U : Frame.Pulses b C n) (V₀ : Set PhasePoint) (R : ℝ) (p : V → RoughPin) (i : V) :=
  Frame.valid a T R (p i) ∧ (b.change (U.forces p)).initial p i ∈ V₀

def DensityBound (U : Frame.Pulses b C n) (R M r₀ : ℝ)
    (ν : V → Measure RoughPin) (μ : V → Measure R3) (i : V) :=
  ∀ (hx : 0 < b.G.dist b.root i), ¬ U.H.Adj (treeParent b.G b.tree b.root i hx) i →
    ν i ≤ major M r₀ n • FreePin.ref a T R (μ i)

variable (root : b.α = fun _ => v₀)
include root f

theorem supporting (a₀ : Support U V₀ R p v) :
    (p v).1 ∈ Icc (-a) T ∧ ‖(p v).2.2‖ ≤ R ∧
    (roughArrayForest b.G b.tree b.root (U.forces p) b.reg.origin ∅ p).vertexPhase
      (Window.canonical F.toDensity) b.reg.origin (fun _ => v₀) v ∈ V₀ := by
  rw [←root,←f]
  exact ⟨a₀.1.1,a₀.1.2,a₀.2⟩

theorem dynamic (a₀ : Dynamics U Q p L) :
    let Y := fun x (t : Icc (-a) T) =>
      (Window.canonical F.toDensity).transport ((U.forces p).integrable x) ⟨0,b.reg.origin⟩
        ((roughArrayForest b.G b.tree b.root (U.forces p) b.reg.origin ∅ p).vertexPhase
          (Window.canonical F.toDensity) b.reg.origin (fun _ => v₀) x) t
    (∀ x t, ‖(Y x t).2‖ ≤ max L C) ∧
    ∀ x y, s(x,y) ∈ Q → ∃ t : Icc 0 T,
      let t' : Icc (-a) T := ⟨t,b.reg.origin.1.trans t.property.1,t.property.2⟩
      ‖(Y x t').1 - (Y y t').1‖ ≤ Jump.width (max L C) n := by
  rw [←root,←f]
  refine ⟨fun i t => (a₀.1 i t t.property).trans (le_max_left ..),?_⟩
  intro x y h
  obtain ⟨t,ht,g⟩ := a₀.2 x y h
  have p : 0 ≤ roughDelta n := Real.rpow_nonneg (by positivity) _
  exact ⟨⟨t,ht⟩,g.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
    (Real.rpow_nonneg p _))⟩

end
end CoulombR12.Short
