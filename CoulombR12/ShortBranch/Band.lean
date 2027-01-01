import CoulombR12.ShortBranch.Chart

/-! Uniform spatial and phase control at the star time by summing along a branch. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ShortBranch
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

def rectangle (C : ℝ) (P U : V → ℝ) : Set (V → PhasePoint) :=
  Set.pi univ fun i => box (C*P i) (C*U i)

lemma rect_m (C : ℝ) (P U : V → ℝ) [Fintype V] : MeasurableSet (rectangle C P U) :=
  MeasurableSet.univ_pi fun _ => box_m

structure Band (F : FlowData a T) (C D t L : ℝ) (P U τ : V → ℝ) (m : ℕ) : Prop where
  room : Room F C m D
  edge : ∀ i, Step F C (P i) (U i) (τ i) t L
  short : ∀ i, |t-τ i| ≤ D

variable (h : Band F C D t L P U τ m)
include h

lemma Band.move (a₀ : Y ∈ rectangle C P U) (i : V) (x : PhasePoint) :
    ‖(coast F t (place F (τ i) x (Y i))-coast F t x).1‖ ≤ width F C*L ∧
    ‖coast F t (place F (τ i) x (Y i))-coast F t x‖ ≤ gain F*(C^2*U i) := by
  have e := h.edge i
  have u : coast F (τ i) (place F (τ i) x (Y i))-coast F (τ i) x = Y i := by
    rw [pin,add_sub_cancel_left]
  have j := a₀ i (mem_univ _)
  have q := gp F
  refine ⟨?_,(travel_bound F e.hs e.ht _ _).trans
    (mul_le_mul_of_nonneg_left (show ‖coast F (τ i) (place F (τ i) x (Y i))-coast F (τ i) x‖ ≤ C^2*U i by rw [u];exact e.toSizes.norm j) q.le)⟩
  · rw [← ShortFlow.path_eq F e.ht]
    exact e.control (by rw [ShortFlow.path_eq F e.hs,u];exact j) right_mem_uIcc

lemma Band.path (a₀ : Y ∈ rectangle C P U) (l : List V) (x : PhasePoint)
    (cap : ∀ i, U i ≤ q) :
    ‖(coast F t (follow F τ x Y l)-coast F t x).1‖ ≤ l.length*(width F C*L) ∧
    ‖coast F t (follow F τ x Y l)-coast F t x‖ ≤ l.length*(gain F*(C^2*q)) := by
  induction l generalizing x with
  | nil => simp [follow]
  | cons i l ih =>
    let z := place F (τ i) x (Y i)
    have m := h.move a₀ i x
    have l₁ := ih z
    have gp₀ := gp F
    have y₁ := m.2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (cap i) (sq_nonneg _)) gp₀.le)
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_mul,one_mul,follow]
    constructor
    · exact (norm_sub_le_norm_sub_add_norm_sub _ (coast F t z).1 _).trans (add_le_add l₁.1 m.1)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (coast F t z) _).trans (add_le_add l₁.2 y₁)

end
end CoulombR12.ShortBranch
