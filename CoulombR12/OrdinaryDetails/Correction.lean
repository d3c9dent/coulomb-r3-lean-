import CoulombR12.OrdinaryDetails.Two
import CoulombR12.OrdinaryDetails.Distance

/-! Direct force correction before splitting at a minimizing centre, from the old silent endpoint identity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OrdinaryDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open JacobianDetails
variable {n : ℕ} {a : ℝ} {V : Set (Fin n)} {L : Layout V}
    {ha : 0 ≤ a} {A : Path a (Op (State n))} {P η X Y r : ℝ}
    {p q : V} {F : Path a (Op R3)} {k f h : ℝ → ℝ} {t u K m c : ℝ}

variable (quiet : L.Silent ha A p q) (d : Dynamic A) (b : L.Bound ha A X)
    (fit : L.Fits a) (reg : (L.matrix ha A).det ≠ 0)
    (hr : |r| ≤ 1) (ok : (L.matrix ha (stage A (boost (pair p q F)) r)).det ≠ 0)
    (y : L.Bound ha (stage A (boost (pair p q F)) r) Y)
    (M : Dominates F k)
include quiet d b fit reg hr ok y M

open Coordinates.Layout (column moment_int)

theorem correction (hu : L.off a u) (ht : t ∈ Icc 0 a)
    (i : V) {x : R3} (hx : ‖x‖ ≤ 1) :
    ‖sep p q (L.column ha (stage A (boost (pair p q F)) r) u i x t) -
      sep p q (L.column ha A u i x t)‖ ≤ 8*X*Y*distance a k t := by
  let g := pair p q F
  let z := L.column ha (stage A (boost g) r) u i x
  have iz : IntegrableOn z (Icc 0 a) := L.green_int_time ha _ u (fire i x)
  have ig := L.green_int ha A ((on_apply (cont_curve ha (boost g)).continuousOn iz).smul r) t
  rw [← map_sub,column,column,L.resolvent_formula ha _ _ fit reg r ok _ ht (Ioo_subset_Icc_self hu.1)]
  apply (le_of_eq (congrArg norm ((sep p q).integral_comp_comm ig).symm)).trans
  apply (norm_integral_le_integral_norm _).trans
  unfold distance
  rw [← integral_const_mul]
  apply integral_mono_ae ((sep p q).integrable_comp ig).norm ((moment_int M t).const_mul _)
  filter_upwards [L.off_ae] with v hv
  apply (quiet.point d b hv ht z F hr).trans
  apply le_trans (mul_le_mul_of_nonneg_left (y.pair_mass i hx hu (Ioo_subset_Icc_self hv.1) p q M)
    (by positivity [b.1]))
  rw [abs_sub_comm t]
  exact le_of_eq (by ring)

theorem row (hu : L.off a u) (i : V) (x : R3) (hx : ‖x‖ ≤ 1) (t : ℝ) (ht : t ∈ Icc 0 a) :
    ‖curve ha F t (diff (L.column ha (stage A (boost (pair p q F)) r) u i x t) p q)‖ ≤
      leading p q (fun t => 2*X*k t) u i t + Y*(8*X*(k t*distance a k t)) := by
  have v : ‖curve ha F t‖ ≤ k t := by rw [at_curve ha F ht]; exact M.2 _
  apply ((curve ha F t).le_of_opNorm_le v _).trans
  have e := correction quiet d b fit reg hr ok y M hu ht i hx
  have u₁ := (norm_le_norm_sub_add _ _).trans (add_le_add e (le_refl _))
  refine (mul_le_mul_of_nonneg_left u₁ (M.nonneg ht)).trans ?_
  unfold leading
  split
  · rename_i h
    obtain ⟨rfl,h⟩ := h
    rw [quiet _ hu _ h, norm_zero]
    exact le_of_eq (by ring)
  have old := (b.constant p q) u hu i x hx t ht
  rw [mul_one] at old
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl old) (M.nonneg ht)).trans_eq (by ring)

end
end CoulombR12.OrdinaryDetails
