import CoulombR12.Exceptional.TimeSlope

/-! Differentiate in the launch date at fixed **relative** velocity.
The two flights to be compared have the same position at that date,
so the two field values cancel to first order. -/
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
namespace Rank
variable {M : ℝ} {j y : R3} {J : Set ℝ}

def kick (z : PhasePoint) (w : R3) : PhasePoint := (z.1,z.2+w)
def start (P : Density T) (z : PhasePoint) (a : ℝ) (w : R3) := kick (P.move 0 a z) w

lemma kick_pos (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (z : PhasePoint) (w : R3) :
    ‖(P.move a b (kick z w)).1 - (P.move a b z).1 - (b-a) • w‖ ≤
      2*P.M*|b-a|^2 := by
  have i := pos_time_taylor P ha ha hb (kick z w)
  have j := pos_time_taylor P ha ha hb z
  rw [P.move_self ha] at i j
  have e := (norm_sub_le _ _).trans (add_le_add i j)
  simp only [kick,smul_add] at e ⊢
  convert e using 2
  · abel
  · ring

lemma shifted_pos (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (z : PhasePoint) (w : R3) :
    dist (P.move a t (kick z w)).1 (P.move a t z).1 ≤ growth P * |t-a| * ‖w‖ := by
  have e := travel_diff P ha ha ht (kick z w) z
  rw [P.move_self ha,P.move_self ha] at e
  have d : dist (kick z w) z = ‖w‖ := by simp [kick,Prod.norm_def,dist_eq_norm]
  rw [d] at e
  simpa only [kick,dist_sub_right] using e

lemma kick_vel (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (z : PhasePoint) (w : R3) :
    ‖(P.move a b (kick z w)).2 - ((P.move a b z).2+w)‖ ≤
      P.M*growth P*‖w‖*|b-a|^2 := by
  have i := P.vel_step ha ha hb (kick z w)
  have j := P.vel_step ha ha hb z
  rw [P.move_self ha] at i j
  have g (x : PhasePoint) :
      IntervalIntegrable (fun r => selfField P.f r (P.move a r x).1) volume a b :=
    (((P.rhs_cont a x).snd.integrableOn_Icc).mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable
  rw [show (P.move a b (kick z w)).2 - ((P.move a b z).2+w) =
       ((P.move a b (kick z w)).2-(kick z w).2) - ((P.move a b z).2-z.2) by
       simp only [kick]; abel,
    i,j,←intervalIntegral.integral_sub (g _) (g _),sq,←mul_assoc]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  have e := uIoc_subset_uIcc hr
  have h := uIcc_subset_Icc ha hb e
  refine (Window.spatial_lip P h _ _).trans ?_
  rw [← dist_eq_norm]
  have n := growth_pos P
  exact (mul_le_mul_of_nonneg_left ((shifted_pos P ha h z w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Local.length_le e) n.le)
      (norm_nonneg _))) P.m_nonneg).trans_eq (by ring)

def drift (P : Density T) (R : ℝ) := 2*P.M + P.M*growth P*R
lemma drift_nn (P : Density T) (rn : 0 ≤ R) : 0 ≤ drift P R := by
  have := P.m_nonneg
  have := growth_pos P
  unfold drift
  positivity

theorem date_change (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (z : PhasePoint) (hw : ‖w‖ ≤ R) :
    dist (P.move b a (start P z b w))
      (start P z a w + ((a-b) • w,0)) ≤ drift P R*|a-b|^2 := by
  have x := P.m_nonneg
  have y := growth_pos P
  have r := (norm_nonneg _).trans hw
  have m := left_mem_Icc.mpr (ha.1.trans ha.2)
  have i := kick_pos P hb ha (P.move 0 b z) w
  have j := kick_vel P hb ha (P.move 0 b z) w
  rw [P.move_comp m hb ha] at i j
  rw [dist_eq_norm,Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,add_zero,start,kick] at i j ⊢
  rw [←sub_sub]
  refine max_le (i.trans ?_) (j.trans ?_)
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans (le_add_of_nonneg_left (by positivity))

end Rank
end Exceptional
end
end CoulombR12
