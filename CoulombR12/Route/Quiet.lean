import CoulombR12.Route.Test

/-! Suppression is local to the path. Forces elsewhere, including any hard pin changing the root trajectory, are functions of the unvaried pins. -/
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

def quiet (H : SimpleGraph V) (c : Sym2 V) :=
  ∀ x ∈ d.inside c, ∀ y, ¬ H.Adj x y

def ordinary (H : SimpleGraph V) (i : V) :=
  ∀ h, ¬ H.Adj (treeParent d.G d.tree d.root i h) i

theorem quiet_pin (h : d.quiet H c') (b : d.free c' i) : d.ordinary H i :=
  fun _ j => h i b.1 _ j.symm

variable (H : SimpleGraph V) (F : V → RoughPin → ℝ → R3)
  (mF : ∀ x p, IntegrableOn (F x p) (Icc (-a) T))
  (bF : ∀ x, Measurable (Function.uncurry (F x)))

def incident := roughIncident d.G d.tree d.root H F mF

include bF in
theorem stable_pins (l : d.ordinary H i) (r : d.ordinary H j) :
    stable (d.incident H F mF) i j := by
  intro p e
  apply (roughIncident_inputs d.G d.tree d.root H F mF bF).1
  intro x hx h
  exact other (show x ≠ i by rintro rfl; exact l hx h)
    (show x ≠ j by rintro rfl; exact r hx h) p e

include bF in
theorem localized :
    Tree.localForces d.G d.tree d.root (d.incident H F mF) :=
  (roughIncident_inputs d.G d.tree d.root H F mF bF).2.2

theorem unforced (h : d.quiet H c') (p : V → RoughPin) (b : i ∈ d.inside c') :
    (d.incident H F mF p).force i = 0 := by
  have j : ¬∃ y, roughChild d.G d.tree d.root H i y := by
    rintro ⟨y,_,_,e⟩
    exact h i b y e
  have k : ¬∃ y, roughChild d.G d.tree d.root H y i := by
    rintro ⟨y,_,_,e⟩
    exact h i b y e.symm
  simp only [incident,roughIncident,dite_eq_right j,ite_eq_right k]

lemma no_impulse (h : d.g.force v = 0) : (d.impulse v).cost = 0 := by
  unfold Returns.Force.cost
  simp [impulse,h]

end Frame

end
end CoulombR12.Route
