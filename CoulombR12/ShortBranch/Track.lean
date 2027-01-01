import CoulombR12.ShortBranch.Band

/-! A single changed translation gives a uniform lower Lipschitz bound even after all further changes on the branch. -/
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

variable (h : Band F C D t L P U τ m)
include h

lemma Band.track (a₀ : Y ∈ rectangle C P U)
    (up : 0 ≤ u) (uv : u ≤ 1) (wide : L ≤ u*C^2)
    (ref : ‖w‖ ≤ gain F * ‖I‖)
    (len : n + l.length ≤ m) (same : ∀ j ∈ l, Y j = Y' j)
    (first : ‖(coast F t x-coast F t y)-w‖ ≤ n * charge F C D * u * ‖I‖) :
    ‖(coast F t (follow F τ x Y l)-coast F t (follow F τ y Y' l))-w‖ ≤
      1/4 * u * ‖I‖ := by
  induction l generalizing n x y with
  | nil =>
    exact first.trans (mul_le_mul_of_nonneg_right
      (h.room.limit (by simpa using len : n ≤ m) up) (norm_nonneg _))
  | cons j l ih =>
    have nl : n ≤ m := by omega
    let X := place F (τ j) x (Y j)
    let Z := place F (τ j) y (Y' j)
    have limit := h.room.limit nl up
    have big : ‖coast F t x-coast F t y‖ ≤ (gain F+1)*‖I‖ := by
      have cap : n * charge F C D * u ≤ 1 := by linarith
      exact (norm_le_norm_sub_add _ w).trans ((add_le_add
        (first.trans (mul_le_of_le_one_left (norm_nonneg _) cap)) ref).trans_eq (by ring))
    have x₀ : coast F (τ j) X-coast F (τ j) x = Y j := by
      unfold X;rw [pin,add_sub_cancel_left]
    have y₀ : coast F (τ j) Z-coast F (τ j) y = Y j := by
      unfold Z;rw [pin,add_sub_cancel_left,same j List.mem_cons_self]
    have cost := h.room.each (x:=X) (z:=Z) (h.edge j) (h.short j) wide
      (by rw [x₀];exact a₀ _ (mem_univ _)) (x₀.trans y₀.symm) big
    rw [follow,follow]
    apply ih (n:=n+1) (by simp only [List.length_cons] at len;omega)
      (fun k a => same k (List.mem_cons_of_mem _ a))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (coast F t x-coast F t y) _).trans
      ((add_le_add cost first).trans_eq ?_)
    push_cast
    ring

lemma Band.changed (a₀ : Y ∈ rectangle C P U) (l : List V) (len : l.length ≤ m)
    (same : ∀ j ∈ l, Y j = Y' j) (x : PhasePoint)
    (kind : L = factor b (τ i) t * side b (P i) (U i))
    (diff : Y i - Y' i = along b I) :
    1/2*factor b (τ i) t*‖I‖ ≤
      ‖(coast F t (follow F τ x Y (i::l))-coast F t (follow F τ x Y' (i::l))).1‖ := by
  let X := place F (τ i) x (Y i)
  let Z := place F (τ i) x (Y' i)
  have shift : coast F (τ i) X - coast F (τ i) Z = along b I := by
    unfold X Z;rw [pin,pin,add_sub_add_left_eq_sub,diff]
  have e := h.edge i
  have intro₁ := ShortFlow.direction e.hs e.ht ((h.short i).trans h.room.short)
    ((mul_le_mul_of_nonneg_left (h.short i) (gp F).le).trans h.room.tiny) b shift
  have d : factor b (τ i) t ∈ Icc (0:ℝ) 1 := by
    cases b
    · exact ⟨zero_le_one,le_rfl⟩
    exact ⟨abs_nonneg _,(h.short i).trans h.room.unit⟩
  have k := h.track (n:=0) (x:=X) (y:=Z) a₀ d.1 d.2
    (kind.le.trans (mul_le_mul_of_nonneg_left (e.toSizes.cap_side b) d.1))
    intro₁.1 (by simpa using len) same (by simp)
  have v := (norm_fst_le _).trans k
  rw [Prod.fst_sub,norm_sub_rev] at v
  have t₁ := intro₁.2.trans ((norm_le_norm_sub_add _ _).trans
    (add_le_add_left v _))
  rw [follow,follow]
  change _ ≤ ‖(coast F t (follow F τ X Y l)-coast F t (follow F τ Z Y' l)).1‖
  linarith only [t₁]

end
end CoulombR12.ShortBranch
