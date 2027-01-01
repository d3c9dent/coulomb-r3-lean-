import CoulombR12.Variation.Flight

/-! Jacobi fields furnish comparison flights by phase stability and symmetry. -/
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

open Exceptional (dFlow blockB dFlow_bound)
open Shooting (speed)

lemma adverse (P : Density T) (ht : t ∈ Icc 0 T) (x v w : R3) :
    m P t (v+w) ≤ ⟪v + (2:ℝ) • w,P.J t x v⟫ + P.M*‖w‖^2 := by
  apply (at_pos P ht _ x).trans
  have g := (abs_le.mp (form_bound (P.bj _ ht x) w)).2
  have k : ⟪v,P.J t x w⟫ = ⟪w,P.J t x v⟫ :=
    (P.sym _ ht _ _ _).symm.trans (real_inner_comm _ _)
  rw [form,map_add,inner_add_left,inner_add_right,inner_add_right,inner_add_left,
    real_inner_smul_left,k]
  exact by unfold form at g;linarith

lemma initial (P : Density T) (ha : a ∈ Icc 0 T) (z : PhasePoint) (v : R3) :
    blockB P a a z v = 0 ∧ speed P a a z v = v := by
  have h := Shooting.velocity P a a z v
  rw [Shooting.self P ha] at h
  exact Prod.mk.inj h.symm

theorem jacobi_flight (P : Density T) (ha : 0 ≤ a) (h : a < b) (hb : b ≤ T)
    (z : PhasePoint) (v : R3) :
    Flight P (fun t => blockB P a t z v) (fun t => speed P a t z v)
      (fun t => P.J t (P.move a t z).1 (blockB P a t z v)) a b := by
  have n : a ∈ Icc 0 T := ⟨ha,h.le.trans hb⟩
  have e : b ∈ Icc 0 T := ⟨ha.trans h.le,hb⟩
  have i : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have o := initial P n z v
  refine ⟨ha,h,hb,o.1,fun t ht => (Shooting.B_deriv P n (i ht) z v).mono i,
    fun t ht => (Shooting.speed_deriv P n (i ht) z v).mono i,
    (Shooting.change_cont P n z (0,v)).snd.mono i,?_,?_,
    fun _ ht w => adverse P (i ht) _ _ w⟩
  · rw [o.2]
    exact ((norm_snd_le _).trans (dFlow_bound P n e z (0,v))).trans_eq
      (by simp [Prod.norm_def])
  rw [o.2]
  have g := dFlow_bound P e n (P.move a b z) (dFlow P a b z (0,v))
  rw [Shooting.inverse P n e,Shooting.velocity] at g
  simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg v)] using g

end
end CoulombR12.Variation
