import CoulombR12.Route.Exit

/-! Read the other branch at the terminal clock, allowing a frozen translation after its varied velocity. -/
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


theorem last_flight (p : V → RoughPin) (b : d.via j y) (off : ¬d.under i y)
    (hs : s ∈ Icc (-a) T) :
    ∃ r, ∃ hr : r ∈ Icc (-a) T, ∃ u : PhasePoint, ∀ e, ∀ t ∈ Icc (-a) T,
      d.run (replace i j p e) y t = (d.B.flow hr (d.g.integrable y)).atPhase
        (d.run (replace i j p e) j r + u) t := by
  rcases b with rfl|b
  · refine ⟨s,hs,0,?_⟩
    intro e t ht
    rw [add_zero]
    exact (d.B.flow_restart d.reg.origin hs ht (d.g.integrable j) _).symm
  have a := d.increasing b
  have s₁ : y ≠ j := by rintro rfl; omega
  have s₂ : y ≠ i := by rintro rfl; exact off (treePath d.G d.tree d.root y).end_mem_support
  let k := d.g.pin d.reg.origin j y (p y)
  refine ⟨k.time,k.time_mem,k.offset,?_⟩
  intro e t ht
  obtain ⟨hy,rfl⟩ := b
  have z := roughArrayForest_child_at d.G d.tree d.root d.g d.B d.reg.origin
    (replace i (treeParent d.G d.tree d.root y hy) p e) d.α hy ht
  dsimp only at z
  rw [other s₂ s₁] at z
  exact z

theorem half (p : V → RoughPin) (b : d.Split v w i j) (h : d.via j y)
    (off : ¬d.under i y) (X : PhasePoint) (hs : s ∈ Icc (-a) T) :
    ∃ k : RoughActualCut d.B (-a) T, k.exitPositionOffset = 0 ∧
      ∀ t ∈ Icc (-a) T, ∀ Z : PhasePoint, k.parent Z.1 t =
        d.run (replace i j p (Branch.make X s (t,Z)).swap) y t := by
  obtain ⟨r,hr,u,f⟩ := d.last_flight p h off hs
  let k : RoughActualCut d.B (-a) T :=
    ⟨s,hs,((d.run p w s).1+X.1,(d.run p w s).2),r,hr,u,d.g.force j,d.g.integrable j,
      d.g.force y,d.g.integrable y,0,0,integrableOn_zero⟩
  refine ⟨k,rfl,?_⟩
  intro t ht Z
  let e := (Branch.make X s (t,Z)).swap
  let q := replace i j p e
  have a : q j = (s,X.1,Z.1) := right (d.different b) p e
  have m : k.bridgePhase Z.1 = d.run q j r + u := by
    rw [d.fly b.right hs hr a]
    have o : d.run q w = d.run p w := (d.parents b p e).2
    rw [o]
    rfl
  unfold RoughActualCut.parent
  rw [m]
  exact (f e t ht).symm

end Frame

end
end CoulombR12.Route
