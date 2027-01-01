import CoulombR12.Exceptional.Derivative

/-! Time estimates for positions and their phase derivative. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

variable {D : ℝ} {l : Launch} {v : R3} {Z : ℝ → R3} {I : Set ℝ} {S : Set R3}
variable {z z' : PhasePoint} {x w : R3} {b : ℝ}
attribute [local irreducible] Density.move

theorem move_bound (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (z z' : PhasePoint) : dist (P.move a t z) (P.move a t z') ≤ growth P * dist z z' :=
  (P.move_lipschitz ha ht).dist_le_mul z z'

theorem move_vel (P : Density T) (ha : a ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    dist (P.move a t z).2 (P.move a s z).2 ≤ P.M * |t-s| := by
  have h := P.vel_dist hs ht (P.move a s z)
  rwa [P.move_comp ha hs ht] at h

theorem travel_diff (P : Density T) (ha : a ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (z z' : PhasePoint) :
    dist ((P.move a t z).1-(P.move a s z).1) ((P.move a t z').1-(P.move a s z').1)
      ≤ growth P * |t-s| * dist z z' := by
  rw [dist_eq_norm,P.pos_step ha hs ht,P.pos_step ha hs ht,
    ←intervalIntegral.integral_sub ((P.curve_cont a z).snd.intervalIntegrable _ _)
      ((P.curve_cont a z').snd.intervalIntegrable _ _),mul_right_comm]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  rw [← dist_eq_norm]
  exact (le_max_right ..).trans (move_bound P ha (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr)) z z')

theorem dPos_deriv (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    HasFDerivAt (fun y => (P.move a t y).1) (dPos P a t z) z :=
  (ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp z (dFlow_deriv P ha ht z)

theorem dPos_time (P : Density T) (ha : a ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (z h : PhasePoint) :
    dist (dPos P a t z h) (dPos P a s z h) ≤ growth P * |t-s| * ‖h‖ := by
  let F (y : PhasePoint) := (P.move a t y).1-(P.move a s y).1
  have i : HasFDerivAt F (dPos P a t z - dPos P a s z) z :=
    (dPos_deriv P ha ht z).sub (dPos_deriv P ha hs z)
  have g : LipschitzWith ⟨growth P * |t-s|,mul_nonneg (growth_pos P).le (abs_nonneg _)⟩ F :=
    LipschitzWith.of_dist_le_mul (travel_diff P ha hs ht)
  have b := norm_fderiv_le_of_lipschitz ℝ (x₀:=z) g
  rw [i.fderiv] at b
  rw [dist_eq_norm]
  exact (dPos P a t z - dPos P a s z).le_of_opNorm_le b h

theorem blockA_time (P : Density T) (ha : a ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (z : PhasePoint) (w : R3) :
    dist (blockA P a t z w) (blockA P a s z w) ≤ growth P * |t-s| * ‖w‖ := by
  exact (dPos_time P ha hs ht z (w,0)).trans_eq (by simp [Prod.norm_def])

theorem pos_time_taylor (P : Density T) (ha : a ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    ‖(P.move a t z).1 - (P.move a s z).1 - (t-s) • (P.move a s z).2‖ ≤ P.M * |t-s|^2 := by
  rw [P.pos_step ha hs ht,←intervalIntegral.integral_const,
    ←intervalIntegral.integral_sub ((P.curve_cont a z).snd.intervalIntegrable _ _) intervalIntegrable_const,
    sq,←mul_assoc]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  have i := uIoc_subset_uIcc hu
  rw [← dist_eq_norm]
  exact (move_vel P ha hs (uIcc_subset_Icc hs ht i) z).trans
    (mul_le_mul_of_nonneg_left (Local.length_le i) P.m_nonneg)

end Exceptional
end
end CoulombR12
