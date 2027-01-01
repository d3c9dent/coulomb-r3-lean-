import CoulombR12.ShortPath.Propagated

/-! The complete short path estimate with two fixed endpoints and the position indicator at the fastest test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ShortPath
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleLocal (orbit orbit_eq zero_mem extInt run)
open CycleVisit (coast gain gp travel travel_bound)
open Returns (Force)
attribute [local irreducible] Force.go Density.move
variable {a T s t r d L C M p q D Q u v H E J B : ℝ} {n m : ℕ}
  {F : FlowData a T} {x y z w x₁ y₁ x₂ y₂ : PhasePoint} {I J₁ : R3}
open ShortFlow (width Step Room Sizes rate along factor side charge)
variable {V : Type} {i j : V} {l r₀ : List V} {b : Bool}
  {τ P U : V → ℝ} {Z Z' Y Y' : V → PhasePoint}
open ShortBranch (Arms Band endGap trueGap rectangle chart)
open Spread (atom)
variable {a₀ : Arms V} {A₀ A₁ : Set (V → PhasePoint)} {E₀ : Set PhasePoint} {S : ℝ}

variable [Fintype V]

variable [DecidableEq V]

lemma Layout.price_bound (h : Layout F C D t L p q P U τ)
    (a₀ : Arms V) (x y : PhasePoint) :
    integral F C t p q P U τ a₀ x y ≤
      ENNReal.ofReal (coefficient C (Fintype.card V) * ratio q U / L^3) := by
  rw [exchange,←combined h]
  exact mul_le_mul' le_rfl (h.price a₀ x y)

lemma Layout.required (h : Layout F C D t L p q P U τ)
    (l : integral F C t p q P U τ a₀ x y ≠ 0) :
    ‖(coast F t x-coast F t y).1‖ ≤ radius F C (Fintype.card V) * L ∧
    ‖coast F t x-coast F t y‖ ≤ radius F C (Fintype.card V) * q := by
  rcases (good F C t p q P U τ a₀ x y).eq_empty_or_nonempty with e|⟨Y,u⟩
  · rw [exchange,e,measure_empty,mul_zero] at l
    exact (l rfl).elim
  exact h.support u

/-- Lemma cycle:shortpath. V indexes the m−1 nonstar edges, hence
also the m−1 interior initial phases. The ordering and the two endpoint
phases can be chosen after all scales and dates have been fixed. -/
theorem lemma_shortpath (F : FlowData a T) (cp : 1 ≤ C) (V : Type)
    [Fintype V] [DecidableEq V] [Nonempty V] :
    ∃ D : ℝ, 0 < D ∧ ∀ (P U τ : V → ℝ) (p q t : ℝ), Sizes C p q →
      (∀ i, Sizes C (P i) (U i)) → (∀ i, U i ≤ q) → t ∈ Icc (-a) T →
      (∀ i, τ i ∈ Icc (-a) T) → (∀ i, |t-τ i| ≤ D) →
      ∀ (a₀ : Arms V) (x y : PhasePoint),
      let L := propagated p t P U τ
      integral F C t p q P U τ a₀ x y ≤
        if ‖(coast F t x-coast F t y).1‖ ≤ radius F C (Fintype.card V)*L then
          ENNReal.ofReal (coefficient C (Fintype.card V) * ratio q U / L^3) else 0 := by
  obtain ⟨D,h⟩ := ShortFlow.exists_room F cp (Fintype.card V)
  refine ⟨D,h.dp,?_⟩
  intro P U τ p q t star scale big date all short a₀ x y L
  have l := layout h star scale big date all short
  split
  · exact l.price_bound a₀ x y
  next no =>
    exact le_of_eq (by by_contra b;exact no (l.required b).1)

end
end CoulombR12.ShortPath
