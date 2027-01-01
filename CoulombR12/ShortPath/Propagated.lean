import CoulombR12.ShortPath.Normalize

/-! Realization of the propagated maximum for arbitrary finite scales and simultaneous test dates. -/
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

variable [Nonempty V]

def propagated (p t : ℝ) (P U τ : V → ℝ) :=
  max p (Finset.univ.sup' Finset.univ_nonempty (fun i => max (P i) (|t-τ i| * U i)))

lemma le_propagated (p t : ℝ) (P U τ : V → ℝ) (i : V) :
    max (P i) (|t-τ i| * U i) ≤ propagated p t P U τ :=
  (Finset.le_sup' (fun j => max (P j) (|t-τ j| * U j)) (Finset.mem_univ i)).trans
    (le_max_right ..)

lemma attained (p t : ℝ) (P U τ : V → ℝ) :
    propagated p t P U τ = p ∨ ∃ (i : V) (b : Bool),
      propagated p t P U τ = factor b (τ i) t * side b (P i) (U i) := by
  obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => max (P i) (|t-τ i| * U i))
  unfold propagated
  rw [e]
  rcases le_total (max (P i) (|t-τ i| * U i)) p with h|h
  · exact .inl (max_eq_left h)
  rw [max_eq_right h]
  right
  rcases le_total (P i) (|t-τ i| * U i) with c|c
  · exact ⟨i,true,max_eq_right c⟩
  exact ⟨i,false,(max_eq_left c).trans (one_mul _).symm⟩

lemma layout (room : Room F C (Fintype.card V) D)
    (star : Sizes C p q) (scale : ∀ i, Sizes C (P i) (U i))
    (big : ∀ i, U i ≤ q) (date : t ∈ Icc (-a) T)
    (all : ∀ i, τ i ∈ Icc (-a) T) (short : ∀ i, |t-τ i| ≤ D) :
    Layout F C D t (propagated p t P U τ) p q P U τ :=
  ⟨⟨room,fun i => ⟨scale i,all i,date,(max_le_iff.mp (le_propagated p t P U τ i)).1,
    (max_le_iff.mp (le_propagated p t P U τ i)).2⟩,short⟩,star,date,big,le_max_left ..,
      attained ..⟩

end
end CoulombR12.ShortPath
