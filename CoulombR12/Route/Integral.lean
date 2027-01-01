import CoulombR12.Route.Ready

/-! Terminal ordinary pin on the full array. All other pins, including incident hard pins leaving the path, retain their original laws. -/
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

variable {ℓ κ Q : ℝ} {f : ℝ → ℝ}

def remaining (P : Density T) (g : (V → RoughPin) → RoughVertexForces V (-a) T)
    (E : Set (V → RoughPin)) (v i j y : V) (C ℓ κ N : ℝ) :=
  (∃ w, d.Split v w i j ∧ d.via j y ∧ stable g i j) ∨
  (∀ p ∈ E, C*roughDelta N ≤ ‖(p j).2.2‖ → ∃ s, (p i).1 ≤ s ∧
    (d.change (g p)).thin P p v y N s ℓ κ)

namespace Exit
variable {d} (h : d.Exit P g c₀ v i y)
include h

theorem integral (b : Ready P a C D R L K r₀ ℓ κ N) (comp : Jump.Compatible G N)
    (size : chordCycleLen d.G c₀ ≤ 300) (hj : d.free c₀ j) (ne : i ≠ j)
    (m₀ : ∀ x, ν x univ ≤ ENNReal.ofReal K)
    (l : ν i ≤ major L r₀ N • FreePin.ref a T R m)
    (r : ν j ≤ major L r₀ N • FreePin.ref a T R n)
    (hg : ∀ x, Measurable fun z : (V → RoughPin) × ℝ => (g z.1).force x z.2)
    (me : MeasurableSet E) (t : ∀ p ∈ E, d.recorded G g c₀ p i y C D R N)
    (rest : d.remaining P g E v i j y C ℓ κ N) :
    d.price ν c₀ E N := by
  obtain ⟨B,f,pay⟩ := b.terminal
  intro fixed
  refine le_trans (section_pair h.free hj ne me (one_le_ofReal b.ordinary.cap) m₀
    (d.free_size _ size) ?_ fixed) pay
  intro p
  refine h.cash b.fit.1 comp b.ordinary.rad hj ne m₀ l r hg me t p ?_
  intro U sub u a₁
  rcases rest with ⟨w,k,g₁,st⟩|z
  · rw [←h.field] at f
    exact (h.cross_cost b.fit.1 k g₁ hj st b.ordinary.rad l r u f a₁).trans
      (le_add_right le_rfl)
  refine le_trans (h.only_cost b.fit.1 b.cell b.ordinary.rad l u a₁ ?_)
    (le_add_left (mul_le_mul_right (m₀ j) _))
  intro e ke
  have x := z (replace i j p e) (sub ke)
  rw [left,right ne] at x
  exact x (a₁ _ ke).2.1.v

end Exit
end Frame

end
end CoulombR12.Route
