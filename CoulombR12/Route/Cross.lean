import CoulombR12.Route.Arrest
import CoulombR12.Route.Half

/-! Reverse the two pinned coordinates. The opposite-branch snapshot then satisfies the original two-translation test. -/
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

def Along (i j v y : V) (p : V → RoughPin) (D R η : ℝ) (e : RoughPin × RoughPin) :=
  let q := replace i j p e
  valid a T R e.1 ∧ valid a T R e.2 ∧ d.Bound q y D ∧
    dist (d.run q v e.1.1).1 (d.run q y e.1.1).1 ≤ η

theorem cross (p : V → RoughPin) (b : d.Split v w i j) (h : d.via j y)
    (off : ¬d.under i y) (dn : 0 ≤ D) (rn : 0 ≤ R)
    (t : ∀ e ∈ U, d.Along i j v y p D R η e) :
    Branch.Admits d.B a T (D+R) R η (Prod.swap ⁻¹' U) := by
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨l,r,_⟩ := t e.swap he
    exact ⟨r.1,l.1,r.2⟩
  intro X s hs
  obtain ⟨k,u,a₁⟩ := d.half p b h off X hs
  refine ⟨k,?_⟩
  intro a ha
  obtain ⟨F,z⟩ := d.arrest (η:=η) dn rn k u ha (d.run p v a).1
  refine ⟨F,?_⟩
  intro Z Hz
  let e := (Branch.make X s (a,Z)).swap
  obtain ⟨l,_,k₁,j₁⟩ := t e Hz
  refine z Z l.2 ?_ ?_
  · rw [a₁ a ha Z]
    exact k₁ _ ha
  rw [a₁ a ha Z,←(d.parents b p e).1]
  exact j₁

end Frame

end
end CoulombR12.Route
