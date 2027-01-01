import CoulombR12.ShortFlow.Room
import CoulombR12.CycleMotion.Inverse

/-! Change the interior initial phases to the measured translations, keeping an arbitrary independent endpoint. -/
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

def delta (F : FlowData a T) (t : ℝ) (x y : PhasePoint) := coast F t y - coast F t x

lemma coast_m (F : FlowData a T) (s : ℝ) : Measurable (coast F s) :=
  (CycleMotion.forward F 0 s).1.measurable

def tip (x : PhasePoint) (Z : V → PhasePoint) : List V → PhasePoint
  | [] => x
  | i::l => tip (Z i) Z l

variable [DecidableEq V]

def read (F : FlowData a T) (τ : V → ℝ) (x : PhasePoint) (Z : V → PhasePoint) :
    List V → V → PhasePoint
  | [] => Z
  | i::l => update (read F τ (Z i) Z l) i (delta F (τ i) x (Z i))

lemma unchanged (h : i ∉ l) :
    read F τ x Z l i = Z i := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at h
    rw [read,update_of_ne h.1,ih h.2]

lemma inside (e : ∀ j ∈ l, Z j = Z' j) (h : i ∈ l) :
    read F τ x Z l i = read F τ x Z' l i := by
  induction l generalizing x with
  | nil => simp at h
  | cons j l ih =>
    have m := e j List.mem_cons_self
    rw [read,read,m]
    rcases eq_or_ne i j with rfl|n
    · rw [update_self,update_self]
    rw [update_of_ne n,update_of_ne n]
    exact ih (fun k u => e k (List.mem_cons_of_mem _ u)) ((List.mem_cons.mp h).resolve_left n)

variable [Fintype V]

theorem read_mp (F : FlowData a T) (τ : V → ℝ) (l : List V) (h : l.Nodup)
    (X : (V → PhasePoint) → PhasePoint) (m : Measurable X)
    (free : ∀ i ∈ l, ∀ Z y, X (update Z i y) = X Z) :
    MeasurePreserving (fun Z => read F τ (X Z) Z l) volume volume := by
  induction l generalizing X with
  | nil => exact MeasurePreserving.id _
  | cons i l ih =>
    obtain ⟨n,u⟩ := List.nodup_cons.mp h
    have w := ih u (fun Z => Z i) (measurable_pi_apply i) (fun j hj Z y =>
      update_of_ne (show i ≠ j from fun r => n (r.symm ▸ hj)) _ _)
    let A := fun Z : V → PhasePoint => delta F (τ i) (X Z) (Z i)
    have am : Measurable A :=
      ((coast_m F _).comp (measurable_pi_apply i)).sub ((coast_m F _).comp m)
    have v := Lag.update_mp (i:=i) (μ:=fun _ => volume) am (by
      intro Z
      have e : (fun y => A (update Z i y)) = fun y => coast F (τ i) y - coast F (τ i) (X Z) := by
        funext y
        simp only [A,delta,update_self,free i List.mem_cons_self]
      rw [e]
      exact (Lag.shift_mp (coast F (τ i) (X Z))).comp (CycleMotion.forward F 0 (τ i)).1)
    have fixed (Z : V → PhasePoint) : X (read F τ (Z i) Z l) = X Z := by
      suffices b : ∀ (r : List V), (∀ j ∈ r, j ∈ l) → ∀ y, X (read F τ y Z r) = X Z from
        b _ (fun _ g => g) _
      intro r
      induction r with
      | nil => intros; rfl
      | cons j r ih =>
        intro sub y
        rw [read,free j (List.mem_cons_of_mem _ (sub _ List.mem_cons_self))]
        exact ih (fun k a => sub k (List.mem_cons_of_mem _ a)) _
    have e : (fun Z => read F τ (X Z) Z (i::l)) =
        (fun Z => update Z i (A Z)) ∘ (fun Z => read F τ (Z i) Z l) := by
      funext Z
      simp only [comp_apply,read,A,fixed,unchanged n]
    rw [e]
    exact v.comp w

end
end CoulombR12.ShortBranch
