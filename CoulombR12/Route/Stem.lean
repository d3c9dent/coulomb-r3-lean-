import CoulombR12.Route.Walk

/-! Varying both pins below a vertex. The second hard pin changes the forcing at its parent but cannot change the stem orbit. -/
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

def independent (g : (V → RoughPin) → RoughVertexForces V (-a) T) (i : V) :=
  ∀ p q, (∀ x, x ≠ i → p x = q x) → g p = g q

theorem ancestor (P : Density T)
    (pins : ∀ y, d.under y x → p y = q y)
    (forces : ∀ y, d.under y x → (g p).force y = (g q).force y) :
    (d.change (g p)).path P p x = (d.change (g q)).path P q x := by
  have l : (d.change (g p)).initial p x = (d.change (g q)).initial q x :=
    roughArrayForest_ancestor_forces d.G d.tree d.root (g p) (g q) d.B d.reg.origin ∅ p q d.α x
      pins forces
  have m : (d.change (g p)).impulse x = (d.change (g q)).impulse x :=
    (d.change (g p)).impulse_eq (forces x (treePath d.G d.tree d.root x).end_mem_support)
  funext t
  rw [path,path,l,m]

theorem stem (P : Density T) (p : V → RoughPin) (e : RoughPin × RoughPin)
    (l : d.edge o i) (r : d.edge i j)
    (f : independent g i) (u : Tree.localForces d.G d.tree d.root g) :
    (d.change (g (replace i j p e))).path P (replace i j p e) o =
      (d.change (g p)).path P p o := by
  have s := d.increasing l
  have t := d.increasing r
  let Q := Function.update p j e.2
  have m : g (replace i j p e) = g Q := by
    apply f
    intro x h
    by_cases b : x = j
    · subst x
      simp [Q,replace,h]
    exact (other h b p e).trans (Function.update_of_ne b _ _).symm
  refine d.ancestor P ?_ ?_
  · intro y k
    have a := d.shallow k
    exact other (by rintro rfl; omega) (by rintro rfl; omega) p e
  intro y k
  have a := d.shallow k
  rw [m]
  refine u Q p y (Function.update_of_ne (by rintro rfl; omega) _ _) ?_
  intro x h j₀
  have b := d.increasing (x:=y) (y:=x) ⟨h,j₀⟩
  exact Function.update_of_ne (by rintro rfl; omega) _ _

end Frame


end
end CoulombR12.Route
