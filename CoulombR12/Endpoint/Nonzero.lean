import CoulombR12.Gauss.Zero
import CoulombR12.Variation.Inverse

/-! No complete focusing at the closed endpoint of the directional condition. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Endpoint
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
open Exceptional (blockB axis axis_norm)
open Shooting (speed rank)
open Directional (constant Nonnegative)
open Variation (X scale constantD)
attribute [local irreducible] Density.J Directional.m
set_option synthInstance.maxSize 8192

theorem velocity_fixed (ha : 0 ≤ a) (h : a < b) (hb : b ≤ T)
    (z : PhasePoint) (v : R3)
    (e : ∀ t ∈ Ioo a b, P.J t (P.move a t z).1 = 0) (ht : t ∈ Icc a b) :
    speed P a t z v = v := by
  have F := Variation.jacobi_flight P ha h hb z v
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (F.cu.mono (Icc_subset_Icc_right ht.2)) (f':=fun _ => (0:R3)) (by
      intro r hr
      have m : r ∈ Ioo a b := ⟨hr.1,hr.2.trans_le ht.2⟩
      have i := F.ut m
      rw [e r m] at i
      exact i) intervalIntegrable_const
  simp only [intervalIntegral.integral_const,smul_zero,
    (Variation.initial P ⟨ha,h.le.trans hb⟩ z v).2] at q
  exact sub_eq_zero.mp q.symm

theorem nonzero (ha : 0 ≤ a) (h : a < b) (hb : b ≤ S) (sT : S ≤ T)
    (q : Nonnegative P S) (z : PhasePoint) : blockB P a b z ≠ 0 := by
  intro k
  have bt := hb.trans sT
  have n : a ∈ Icc 0 T := ⟨ha,h.le.trans bt⟩
  have e (t) (ht : t ∈ Ioo a b) : P.J t (P.move a t z).1 = 0 := by
    have it : t ∈ Icc 0 T := Icc_subset_Icc ha bt (Ioo_subset_Icc_self ht)
    apply Gauss.minimal P it
    intro w
    obtain ⟨v,rfl⟩ := Variation.onto (Variation.injective ha ht.1 (ht.2.le.trans hb)
      sT q (by linarith [ht.2]) z) w
    have F := Variation.jacobi_flight P ha h bt z v
    exact F.attains hb sT q (by rw [k];rfl) (Ioo_subset_Icc_self ht)
  let v := axis 0
  have i := RankTest.speed_integral P n n (show b ∈ Icc 0 T from ⟨ha.trans h.le,bt⟩) z v
  rw [intervalIntegral.integral_congr (g:=fun _ => v) (by
    rw [uIcc_of_le h.le]; exact fun _ ht => velocity_fixed ha h bt z v e ht),
    intervalIntegral.integral_const,k,RankTest.B_self P n] at i
  change (0:R3)-0 = _ at i
  rw [sub_zero] at i
  have r := (smul_eq_zero.mp i.symm).resolve_left (sub_pos.mpr h).ne'
  have m := axis_norm 0
  change ‖v‖ = 1 at m
  simp [r] at m

end
end CoulombR12.Endpoint
