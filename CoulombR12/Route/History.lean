import CoulombR12.Route.Stem

/-! Restrictions carried by a single history on a short path with an incident very large physical weight. The observation must still occur on that same prefix. -/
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

structure Trail (G : Gate P) (c : Sym2 V) (p : V → RoughPin)
    (x y : V) (C D R N s : ℝ) : Prop where
  interval : s ∈ Icc 0 T
  pin : ∀ i, d.free c i → valid a T R (p i) ∧ (p i).1 ≤ s ∧
    ‖(p i).2.1‖ ≤ Jump.width C N ∧ Jump.early (roughDelta N) (p i)
  speed : ∀ i ∈ d.inside c, d.Bound p i D
  initial : ∀ i ∈ d.inside c,
    Jump.padded G.inner (N^Jump.freeExp) (d.initial p i)
  launch : ∀ i ∈ d.inside c, ∀ j ∈ d.inside c,
    ∀ z : R3, ‖z‖ ≤ Jump.width C N → G.Prefix (d.path P p i) z (d.position P p j) s
  hit : ∃ t ∈ Icc 0 s, dist (d.position P p x t) (d.position P p y t) ≤ Jump.width C N

theorem flip_trail (b : d.Trail G c₀ p x y C D R N s) :
    d.Trail G c₀ p y x C D R N s := by
  obtain ⟨t,k,g⟩ := b.hit
  exact ⟨b.interval,b.pin,b.speed,b.initial,b.launch,t,k,(_root_.dist_comm _ _).trans_le g⟩

theorem standard (z : d.B = Window.canonical P) (b : d.Trail G c₀ p x y C D R N s)
    (l : x ∈ d.inside c₀) (r : y ∈ d.inside c₀) (u : Jump.width C N ≤ η) :
    d.Meet p x y D η := by
  obtain ⟨t,ht,g⟩ := b.hit
  have v := Icc_subset_Icc le_rfl b.interval.2 ht
  unfold position at g
  rw [d.path_eq z _ _ v,d.path_eq z _ _ v,dist_eq_norm] at g
  exact ⟨b.speed x l,b.speed y r,t,v,g.trans u⟩

theorem inside_parent (h : d.edge v i) (f : d.free c₀ i) : v ∈ d.inside c₀ := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨_,_,b⟩ := f
  exact b

lemma child_time (h : d.Trail G c₀ p x y C D R N s) (f : d.free c₀ i)
    (n : 0 ≤ (p i).1) : (p i).1 ∈ Icc 0 s :=
  ⟨n,(h.pin i f).2.1⟩

end Frame


end
end CoulombR12.Route
