import CoulombR12.Route.Witness

/-! Condition on pins outside the selected pair. When the event is nonempty its fixed stem inherits the speed bound from one actual completion. -/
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

structure Change (P : Density T) (g : (V → RoughPin) → RoughVertexForces V (-a) T)
    (π : RoughPin → Force T) (o i j : V) : Prop where
  field : d.B = Window.canonical P
  first : d.edge o i
  last : d.edge i j
  ordinary : independent g i
  near : Tree.localForces d.G d.tree d.root g
  sign : ∀ p, (g p).force i = (Jump.reverse (π (p j))).g ∧
    (g p).force j = (π (p j)).g

variable {d} in
lemma Change.ne (u : d.Change P g π o i j) : i ≠ j := by
  have b := d.increasing u.last
  rintro rfl
  omega

def recorded (G : Gate P) (g : (V → RoughPin) → RoughVertexForces V (-a) T)
    (c : Sym2 V) (p : V → RoughPin) (x y : V) (C D R N : ℝ) :=
  ∃ s, (d.change (g p)).Trail G c p x y C D R N s

theorem stem_speed (u : d.Change P g π o i j) (hi : d.free c₀ i)
    (v : d.recorded G g c₀ (replace i j p e) j o C D R N) :
    Branch.Speed (d.change (g p) |>.position P p o) T D := by
  obtain ⟨s,y⟩ := v
  have t := (d.change (g (replace i j p e))).path_speed (P:=P)
    u.field (y.speed o (d.inside_parent u.first hi))
  unfold position at t
  rw [d.stem P p e u.first u.last u.ordinary u.near] at t
  exact t

theorem varying (u : d.Change P g π o i j) (b : Jump.Scale P C D N)
    (hi : d.free c₀ i) (hj : d.free c₀ j)
    (v : d.recorded G g c₀ (replace i j p e) j o C D R N)
    (w : Jump.Kept T C (roughDelta N) e)
    (k : Jump.Admits π e.2 C (Jump.duration N) (Jump.width C N) (roughDelta N)) :
    Jump.kept G π ((d.change (g p)).path P p o) ((d.change (g p)).position P p o)
      C D R (Jump.duration N) (Jump.width C N) (roughDelta N) e := by
  obtain ⟨s,y⟩ := v
  obtain ⟨l,r⟩ := u.sign (replace i j p e)
  have t := (d.change (g (replace i j p e))).witnessed (π:=π) b u.field u.first u.last hi hj y
    (by rw [left,right u.ne]; exact w) l r (by rw [right u.ne]; exact k)
  unfold position at t
  rw [left,right u.ne,Prod.mk.eta,d.stem P p e u.first u.last u.ordinary u.near] at t
  exact t

end Frame


end
end CoulombR12.Route
