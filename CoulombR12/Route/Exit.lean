import CoulombR12.Route.Snap

/-! The parent and the opposite endpoint do not change when an ordinary terminal pin varies. All incident forces are pulled back to their actual values. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Route
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {i j v w x y z o : V}
    {a T D R s t u r δ η : ℝ} {p q : V → RoughPin} {E : Set (V → RoughPin)}
    {e : RoughPin × RoughPin}
variable {M c A : ℝ≥0∞} {ν : V → Measure RoughPin} [∀ x, IsFiniteMeasure (ν x)]
    {m n : Measure R3} [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    {g : (V → RoughPin) → RoughVertexForces V (-a) T}
    {free : V → Prop} [DecidablePred free] {k : ℕ}

variable {B : RoughSpatialField} {N L K r₀ : ℝ}

open Returns
variable {P : Density T} {C : ℝ} {U : Set (RoughPin × RoughPin)}

variable {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)] {c' : Sym2 V} {H : SimpleGraph V}

namespace Frame
variable (d : Frame V a T)

open Probe
attribute [local irreducible] Density.move Force.go
variable {G : Gate P} {s₀ : ℝ} {H₀ : Force T} {Z : ℝ → R3} {X : ℝ → PhasePoint}
    {π : RoughPin → Force T}
variable {c₀ : Sym2 V}

structure Exit (P : Density T) (g : (V → RoughPin) → RoughVertexForces V (-a) T)
    (c : Sym2 V) (v i y : V) : Prop where
  field : d.B = Window.canonical P
  link : d.edge v i
  free : d.free c i
  inside : y ∈ d.inside c
  outside : ¬ d.under i y
  immobile : independent g i
  force : ∀ p, (g p).force i = 0

namespace Exit
variable {d} (h : d.Exit P g c₀ v i y)
include h

theorem fixed (p : V → RoughPin) (j : V) (l r z : RoughPin) (b : ¬d.under i x) :
    (d.change (g (replace i j p (l,z)))).path P (replace i j p (l,z)) x =
    (d.change (g (replace i j p (r,z)))).path P (replace i j p (r,z)) x := by
  have s (w : V) (a : w ≠ i) : replace i j p (l,z) w = replace i j p (r,z) w := by
    simp only [replace,ite_eq_right a]
  exact d.ancestor P (fun w a => s w (by rintro rfl; exact b a)) (by
    intro w _
    rw [h.immobile _ _ s])

theorem before : ¬d.under i v := by
  intro t
  have := d.shallow t
  have := d.increasing h.link
  omega

theorem anchor (p : V → RoughPin) (j : V) (l r z : RoughPin) :
    (d.change (g (replace i j p (l,z)))).position P (replace i j p (l,z)) y =
    (d.change (g (replace i j p (r,z)))).position P (replace i j p (r,z)) y := by
  unfold position
  rw [h.fixed p j l r z h.outside]

end Exit
end Frame

end
end CoulombR12.Route
