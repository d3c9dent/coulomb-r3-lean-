import CoulombR12.Route.Ordinary
import CoulombR12.Jump.Fit

/-! Positive-time versions of the signed pin recursion. The clipped continuation is continuous on the line. -/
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

theorem path_cont (P : Density T) (p : V → RoughPin) (x : V) :
    Continuous (d.path P p x) :=
  (d.impulse x).continuous_go P continuous_const continuous_id continuous_const

def position (P : Density T) (p : V → RoughPin) (v : V) (t : ℝ) :=
  (d.path P p v t).1

theorem path_speed (e : d.B = Window.canonical P) (b : d.Bound p x D) :
    Branch.Speed (d.position P p x) T D := by
  intro u i t j
  unfold position
  rw [d.path_eq e p x i,d.path_eq e p x j]
  exact d.speed b _ i _ j

theorem start_at (e : d.B = Window.canonical P) (p : V → RoughPin) (x : V) :
    d.path P p x 0 = d.initial p x := by
  rw [d.path_eq e p x (left_mem_Icc.mpr d.reg.origin.2),d.origin]

theorem walk (e : d.B = Window.canonical P) (k : d.edge v x) (p : V → RoughPin)
    (u : (p x).1 ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    d.path P p x t =
      (d.impulse x).go P (p x).1 t (Probe.origin (d.path P p v) (p x).2.1 (p x).1 (p x).2.2) := by
  have i : (p x).1 ∈ Icc (-a) T := ⟨d.reg.origin.1.trans u.1,u.2⟩
  have j : t ∈ Icc (-a) T := ⟨d.reg.origin.1.trans ht.1,ht.2⟩
  rw [d.path_eq e p x ht,d.fly (p:=p) (l:=(p x).2.1) (r:=(p x).2.2) k i j rfl,
    d.restrict_flow (d.g.integrable x) (d.impulse x).int u ht,e,Force.go_eq _ _ u ht]
  unfold Probe.origin Fork.base
  rw [d.path_eq e p v u]
  congr 1
  exact Prod.ext (add_zero _).symm rfl

theorem start_speed (e : d.B = Window.canonical P) (k : d.edge v x)
    (u : (p x).1 ∈ Icc 0 T) (b : d.Bound p x D) :
    ‖(Probe.origin (d.path P p v) (p x).2.1 (p x).1 (p x).2.2).2‖ ≤ D := by
  have l := d.walk e k p u u
  rw [Force.go_self _ _ u] at l
  rw [←l,d.path_eq e p x u]
  exact b _ ⟨d.reg.origin.1.trans u.1,u.2⟩

theorem impulse_eq (i : d.g.force x = H₀.g) : d.impulse x = H₀ := by
  cases H₀
  unfold impulse
  congr 1

end Frame


end
end CoulombR12.Route
