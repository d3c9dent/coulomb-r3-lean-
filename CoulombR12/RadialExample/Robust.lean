import CoulombR12.RadialExample.Reference
import CoulombR12.IntervalChange.Beyond

/-! Robustness of the critical-plane gap and of a strictly negative test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RadialExample
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
open Isometries (Invariant)
open Angular (spin Separated)
open Exceptional (axis axis_norm)
open Directional (Arc score integrand m)
open Radial (Inside)
variable {I : Initial} {f u : ℝ → R3}
set_option synthInstance.maxSize 8192

open Directional (Trial Negative action path kinetic form form_bound energy_bound)

lemma perturb (P Q : Density T) (tn : 0 ≤ T) (en : 0 ≤ ε) (h : Trial u T)
    (g : ∀ t ∈ Icc 0 T, ∀ x, ‖Q.J t x - P.J t x‖ ≤ ε) :
    |action Q u T - action P u T| ≤ ε * T^2 * kinetic u T := by
  rw [Directional.action_eq h.toSquare Q tn le_rfl,Directional.action_eq h.toSquare P tn le_rfl,
    add_sub_add_left_eq_sub,← intervalIntegral.integral_sub (h.potential Q tn le_rfl)
      (h.potential P tn le_rfl),← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=ε*(T*kinetic u T)) (fun t ht => ?_)).trans_eq
  · rw [sub_zero,abs_of_nonneg tn]
    ring
  have a : t ∈ Icc 0 T := uIcc_of_le tn ▸ uIoc_subset_uIcc ht
  rw [Real.norm_eq_abs]
  exact (Directional.perturb Q P a a _ (g _ a)).trans
    (mul_le_mul_of_nonneg_left (energy_bound h.toSquare a) en)

lemma gap (P Q : Density T) (tn : 0 ≤ T) (h : Invariant (P.f 0))
    (e : P.c₀ < r) (k : ε < 1/r^3)
    (g : ∀ x, ‖Q.J 0 x - P.J 0 x‖ ≤ ε) : Critical.Gap Q := by
  have o := left_mem_Icc.mpr tn
  have rp := lt_trans (zero_lt_one.trans_le P.hc₀) e
  intro x v vn j
  have a := Radial.negative o h
    (show Inside (P.f 0) P.c₀ from fun z nz => (norm_fst_le _).trans (P.jet.supp _ o z nz)) rp e v
  have b := Radial.tangent o h j
  have c := (abs_le.mp (Directional.perturb Q P o o v g)).2
  have d := (abs_le.mp (form_bound (g x) v)).1
  change -(ε * ‖v‖^2) ≤ ⟪v,Q.J 0 x v-P.J 0 x v⟫ at d
  rw [inner_sub_right] at d
  have l := mul_lt_mul_of_pos_right k (pow_pos (norm_pos_iff.mpr vn) 2)
  unfold form at b ⊢
  rw [show -2/r^3 = -2*(1/r^3) by ring] at a
  linarith only [a,b,c,d,l]

/-- Both strict conditions needed for the change of interval are open in
the uniform norm of the field gradient, on a common classical interval. -/
theorem robust (P : Density T) (tn : 0 ≤ T) (h : Invariant (P.f 0)) (n : Negative P T) :
    ∃ ε > 0, ∀ Q : Density T, (∀ t ∈ Icc 0 T, ∀ x, ‖Q.J t x - P.J t x‖ ≤ ε) →
      Critical.Gap Q ∧ Negative Q T := by
  obtain ⟨v,a,b⟩ := n
  let r := P.c₀+1
  have e : P.c₀ < r := by unfold r; linarith
  have rp := lt_trans (zero_lt_one.trans_le P.hc₀) e
  let C := T^2*kinetic v T
  have cn : 0 ≤ C := mul_nonneg (sq_nonneg _) (Directional.kinetic_nn v tn)
  let ε := min (1/r^3/2) (-action P v T / (C+1))
  have ep : 0 < ε := by unfold ε; have := neg_pos.mpr b; positivity
  have k : ε < 1/r^3 := (min_le_left ..).trans_lt (half_lt_self (by positivity))
  refine ⟨ε,ep,fun Q g => ⟨gap P Q tn h e k (g _ (left_mem_Icc.mpr tn)),v,a,?_⟩⟩
  have i := (abs_le.mp (perturb P Q tn ep.le a g)).2
  have j : ε * (C+1) ≤ -action P v T :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  rw [mul_assoc] at i
  change action Q v T - action P v T ≤ ε*C at i
  linarith only [ep,i,j]

end
end CoulombR12.RadialExample
