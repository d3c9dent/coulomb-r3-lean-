import CoulombR12.ShortBranch.Read

/-! Reconstructing a branch from its endpoint and its list of translations. -/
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

def change (F : FlowData a T) (s : ℝ) := Equiv.ofBijective (coast F s)
  (CycleMotion.forward F 0 s).2

def place (F : FlowData a T) (s : ℝ) (x z : PhasePoint) :=
  (change F s).symm (coast F s x + z)

lemma pin (F : FlowData a T) (s : ℝ) (x z : PhasePoint) :
    coast F s (place F s x z) = coast F s x + z :=
  (change F s).apply_symm_apply _

lemma pull (F : FlowData a T) (s : ℝ) (x y : PhasePoint) :
    place F s x (delta F s x y) = y := by
  rw [place,delta,add_sub_cancel]
  exact (change F s).symm_apply_apply _

lemma move_m (F : FlowData a T) (s : ℝ) :
    Measurable (uncurry (place F s)) :=
  (CycleMotion.inv_m (change F s) (coast_m F s)).comp
    (((coast_m F s).comp measurable_fst).add measurable_snd)

def follow (F : FlowData a T) (τ : V → ℝ) (x : PhasePoint) (Y : V → PhasePoint) :
    List V → PhasePoint
  | [] => x
  | i::l => follow F τ (place F (τ i) x (Y i)) Y l

lemma follow_m (F : FlowData a T) (τ : V → ℝ) (l : List V)
    (X : (V → PhasePoint) → PhasePoint) (m : Measurable X) :
    Measurable (fun Y => follow F τ (X Y) Y l) := by
  induction l generalizing X with
  | nil => exact m
  | cons i l ih =>
    exact ih _ ((move_m F (τ i)).comp (m.prodMk (measurable_pi_apply i)))

lemma fixed (e : ∀ i ∈ l, Y i = Y' i) :
    follow F τ x Y l = follow F τ x Y' l := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [follow,follow,e i List.mem_cons_self]
    exact ih fun j h => e _ (List.mem_cons_of_mem _ h)

lemma recover [DecidableEq V] (h : l.Nodup)
    (e : ∀ i ∈ l, Y i = read F τ x Z l i) :
    follow F τ x Y l = tip x Z l := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    rw [follow,e _ List.mem_cons_self,read,update_self,pull,tip]
    apply ih b
    intro j hj
    rw [e _ (List.mem_cons_of_mem _ hj),read,update_of_ne (show j ≠ i from
      fun w => a (w ▸ hj))]

end
end CoulombR12.ShortBranch
