import CoulombR12.Escape.Exposure

/-! The normalized velocity block tends to the identity, uniformly down to zero lag. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Escape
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
open Returns (growth growth_pos)
open Exceptional (blockB)
open Shooting (speed)
open RankTest (matrix)
attribute [local irreducible] Density.J
set_option synthInstance.maxSize 8192

theorem velocity (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (h : a ≤ t) (z : PhasePoint) (v : R3) :
    ‖speed P a t z v-v‖ ≤ total P a z * (growth P*‖v‖) := by
  let F (s) := P.J s (P.move a s z).1 (blockB P a s z v)
  let L := ContinuousLinearMap.snd ℝ R3 R3
  have i : IntervalIntegrable (Shooting.change P a z (0,v)) volume a t :=
    ((Shooting.change_cont P ha z (0,v)).mono (uIcc_subset_Icc ha ht)).intervalIntegrable
  have e := L.intervalIntegral_comp_comm (μ:=volume) i
  rw [← Shooting.jacobi P ha ha ht,map_sub,Shooting.self P ha] at e
  change (∫ s in a..t, F s) = speed P a t z v-v at e
  rw [← e,intervalIntegral.integral_of_le h,← integral_Icc_eq_integral_Ioc]
  have sub := Icc_subset_Icc ha.1 ht.2
  have g := (continuous_size P a z).integrableOn_Icc (μ:=volume)
  have b : ∀ s ∈ Icc a t, ‖F s‖ ≤ size P a z s * (growth P*‖v‖) := by
    intro s hs
    exact ((P.J s (P.move a s z).1).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (Exceptional.blockB_bound P ha (sub hs) z v) (norm_nonneg _))
  apply (norm_integral_le_of_norm_le ((g.mono_set sub).mul_const (growth P*‖v‖))
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall b))).trans
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (setIntegral_mono_set g (Eventually.of_forall
    fun _ => norm_nonneg _) (Eventually.of_forall sub)) (mul_nonneg (growth_pos P).le (norm_nonneg _))

lemma operator (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (h : a ≤ t) (z : PhasePoint) :
    ‖speed P a t z - ContinuousLinearMap.id ℝ R3‖ ≤ total P a z * growth P := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (total_nn ..) (growth_pos _).le)
  intro v
  rw [mul_assoc]
  exact velocity P ha ht h z v

theorem estimate (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (h : a ≤ b) (z : PhasePoint) :
    ‖matrix P a b z - ContinuousLinearMap.id ℝ R3‖ ≤ total P a z * growth P := by
  have c : Continuous (fun t => speed P a ((b-a)*t+a) z) :=
    RankTest.speed_cont P (ha.1.trans ha.2) continuous_const (by fun_prop) continuous_const
  have e : (ContinuousLinearMap.id ℝ R3) =
      ∫ _t in (0:ℝ)..1, ContinuousLinearMap.id ℝ R3 := by simp
  rw [RankTest.matrix,e,← intervalIntegral.integral_sub (c.intervalIntegrable _ _) intervalIntegrable_const]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=total P a z * growth P)
    (fun t ht => ?_)).trans_eq
  · simp
  have u : t ∈ Icc (0:ℝ) 1 := uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1) ▸ uIoc_subset_uIcc ht
  have i : a ≤ (b-a)*t+a := le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr h) u.1)
  have j : (b-a)*t+a ≤ b := by nlinarith [u.2]
  exact operator P ha ⟨ha.1.trans i,j.trans hb.2⟩ i z

theorem uniform (P : Density T) (ht : 0 ≤ T) (p : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b →
      ∀ z : PhasePoint, R < ‖z‖ → ‖matrix P a b z - ContinuousLinearMap.id ℝ R3‖ ≤ ε := by
  obtain ⟨R,b,k⟩ := small P ht (div_pos p (growth_pos P))
  exact ⟨R,b,fun _ i _ j h z u => (estimate P i j h z).trans
    ((le_div_iff₀ (growth_pos P)).mp (k _ i _ u))⟩

end
end CoulombR12.Escape
