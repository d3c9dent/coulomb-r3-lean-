import CoulombR12.Route.Frame

/-! A directed suffix acts on its initial phase by a volume-preserving map independent of all shallower pin coordinates. -/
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

namespace Frame
variable (d : Frame V a T)

theorem fly (h : d.edge x y) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    {l r : R3} (hp : p y = (s,l,r)) :
    d.run p y t = (d.B.flow hs (d.g.integrable y)).atPhase (d.run p x s + (l,r)) t := by
  obtain ⟨h,rfl⟩ := h
  exact roughArrayForest_child_at_raw d.G d.tree d.root d.g d.B d.reg.origin p d.α h hs ht l r hp

theorem propagate (p : V → RoughPin) (h : d.edge x y) :
    d.initial p y = (d.g.pin d.reg.origin x y (p y)).transport d.B d.reg.origin (d.initial p x) := by
  obtain ⟨h,rfl⟩ := h
  unfold initial
  rw [RoughRootedForest.vertexPhase_parent]
  simp [forest,roughArrayForest,h]

abbrev below (x y : V) := Relation.ReflTransGen d.edge x y

theorem order (h : d.below x y) : d.depth x ≤ d.depth y := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans (Nat.le_of_succ_le (d.increasing e).le)

theorem suffix (p : V → RoughPin) (h : d.below j x) (b : d.depth i ≤ d.depth j) :
    ∃ Φ : PhasePoint → PhasePoint, MeasurePreserving Φ volume volume ∧
      ∀ e, d.initial (replace i j p e) x = Φ (d.initial (replace i j p e) j) := by
  induction h with
  | refl => exact ⟨id,MeasurePreserving.id _,fun _ => rfl⟩
  | @tail v w hv h ih =>
    obtain ⟨Φ,f,k⟩ := ih
    let step := d.g.pin d.reg.origin v w (p w)
    refine ⟨step.transport d.B d.reg.origin ∘ Φ,(step.transport_preserves d.B d.reg.origin
      d.reg.sym).comp f,?_⟩
    intro e
    have d₁ := d.order hv
    have d₂ := d.increasing h
    have wi : w ≠ i := by rintro rfl; omega
    have wj : w ≠ j := by rintro rfl; omega
    rw [d.propagate _ h,other wi wj,k]
    rfl

theorem speed (z : d.Bound p x D) :
    Branch.Speed (fun t => (d.run p x t).1) T D := by
  intro u hu t ht
  exact d.B.position_speed d.reg.origin (d.g.integrable x) (d.initial p x) z
    ⟨u,d.reg.origin.1.trans hu.1,hu.2⟩ ⟨t,d.reg.origin.1.trans ht.1,ht.2⟩

end Frame

end
end CoulombR12.Route
