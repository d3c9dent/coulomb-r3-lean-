import CoulombR12.Variation.Jacobi
import CoulombR12.Variation.Separation
import CoulombR12.Variation.Equality

/-! The least singular value in both time orders and the strict criterion. -/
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

theorem strict (ha : 0 ≤ a) (h : a < b) (hb : b ≤ S) (sT : S ≤ T)
    (q : 0 < constant P S) (z : PhasePoint) : Injective (blockB P a b z) := by
  intro v w e
  have g : blockB P a b z (v-w) = 0 := by rw [map_sub,e,sub_self]
  have k := (jacobi_flight P ha h (hb.trans sT) z (v-w)).strict hb sT q g
  rw [(initial P ⟨ha,h.le.trans (hb.trans sT)⟩ z _).2] at k
  exact sub_eq_zero.mp k

theorem block (ha : 0 ≤ a) (h : a < b) (hb : b ≤ S) (sT : S ≤ T)
    (q : Nonnegative P S) (d0 : 0 < d) (h₀ : d ≤ b-a) (z : PhasePoint) (v : R3) :
    (S-(b-a))*‖v‖ ≤ scale P d * ‖blockB P a b z v‖ := by
  have i := (jacobi_flight P ha h (hb.trans sT) z v).separated hb sT q d0 h₀
  rwa [(initial P ⟨ha,h.le.trans (hb.trans sT)⟩ z _).2] at i

theorem injective (ha : 0 ≤ a) (h : a < b) (hb : b ≤ S) (sT : S ≤ T)
    (q : Nonnegative P S) (Δ : b-a < S) (z : PhasePoint) :
    Injective (blockB P a b z) := by
  intro v w e
  have g := block ha h hb sT q (sub_pos.mpr h) le_rfl z (v-w)
  rw [map_sub,e,sub_self,norm_zero,mul_zero] at g
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right g (sub_pos.mpr Δ)) (norm_nonneg _)))

theorem onto {A : R3 →L[ℝ] R3} (h : Injective A) : Surjective A :=
  (LinearMap.injective_iff_surjective (f:=A.toLinearMap)).mp h

theorem reverse (ha : 0 ≤ a) (h : a < b) (hb : b ≤ S) (sT : S ≤ T)
    (q : Nonnegative P S) (d0 : 0 < d) (h₀ : d ≤ b-a) (z : PhasePoint) (v : R3) :
    (S-(b-a))*‖v‖ ≤ scale P d * ‖blockB P b a (P.move a b z) v‖ := by
  have i : a ∈ Icc 0 T := ⟨ha,h.le.trans (hb.trans sT)⟩
  have j : b ∈ Icc 0 T := ⟨ha.trans h.le,hb.trans sT⟩
  have k := scale_pos P d (j.1.trans j.2)
  rcases (show b-a ≤ S by linarith).eq_or_lt with e|e
  · rw [e,sub_self,zero_mul]; exact mul_nonneg k.le (norm_nonneg _)
  by_cases m : v = 0
  · simp [m]
  obtain ⟨w,g⟩ := onto (injective ha h hb sT q e z) v
  have a₁ := block ha h hb sT q d0 h₀ z w
  rw [g] at a₁
  have a₂ := Shooting.pairing P i j z w v
  rw [g,real_inner_self_eq_norm_sq] at a₂
  have a₃ := (abs_le.mp (abs_real_inner_le_norm w (blockB P b a (P.move a b z) v))).1
  have a₄ : ‖v‖^2 ≤ ‖w‖ * ‖blockB P b a (P.move a b z) v‖ := by linarith only [a₂,a₃]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr m)
  linarith only [mul_le_mul_of_nonneg_left a₄ (sub_pos.mpr e).le,
    mul_le_mul_of_nonneg_right a₁ (norm_nonneg (blockB P b a (P.move a b z) v))]

end
end CoulombR12.Variation
