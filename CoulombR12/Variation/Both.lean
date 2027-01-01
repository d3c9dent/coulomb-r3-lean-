import CoulombR12.Variation.Finite
import CoulombR12.Variation.Block

/-! Both time orders, global launches and targets, down to zero excess length. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Variation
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
open Returns (growth growth_pos growth_one)
open Directional
variable {u f g h i j : ℝ → R3}
attribute [local irreducible] m

open Exceptional (blockB)
open Shooting (speed rank)

def constantD (P : Density T) (d : ℝ) := max (scale P d) (reverseScale P d)

theorem positive (P : Density T) (d : ℝ) (t : 0 ≤ T) : 0 < constantD P d :=
  (scale_pos P d t).trans_le (le_max_left ..)

theorem two_sided (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S) (sT : S ≤ T)
    (q : Nonnegative P S) (d0 : 0 < d) (h₀ : d ≤ |b-a|) (x v w : R3) :
    (S-|b-a|)*dist v w ≤ constantD P d * dist (X P a b x v) (X P a b x w) := by
  rcases le_total a b with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h₀ ⊢
    exact (forward ha.1 (sub_pos.mp (d0.trans_le h₀)) hb.2 sT q d0 h₀ x v w).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at h₀ ⊢
  exact (backward hb.1 (sub_pos.mp (d0.trans_le h₀)) ha.2 sT q d0 h₀ x v w).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)

theorem least (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S) (sT : S ≤ T)
    (q : Nonnegative P S) (d0 : 0 < d) (h₀ : d ≤ |b-a|) (z : PhasePoint) (v : R3) :
    (S-|b-a|)*‖v‖ ≤ scale P d * ‖blockB P a b z v‖ := by
  rcases le_total a b with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h₀ ⊢
    exact block ha.1 (sub_pos.mp (d0.trans_le h₀)) hb.2 sT q d0 h₀ z v
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at h₀ ⊢
  have i : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right sT
  have k := reverse hb.1 (sub_pos.mp (d0.trans_le h₀)) ha.2 sT q d0 h₀ (P.move a b z) v
  rwa [P.move_comp (i ha) (i hb) (i ha),P.move_self (i ha)] at k

theorem regular (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S) (sT : S ≤ T)
    (q : Nonnegative P S) (ne : b ≠ a) (Δ : |b-a| < S) (z : PhasePoint) :
    Injective (blockB P a b z) := by
  intro v w e
  have g := least ha hb sT q (abs_pos.mpr (sub_ne_zero.mpr ne)) le_rfl z (v-w)
  rw [map_sub,e,sub_self,norm_zero,mul_zero] at g
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right g (sub_pos.mpr Δ)) (norm_nonneg _)))

end
end CoulombR12.Variation
