import CoulombR12.JumpPin.Uniform
import CoulombR12.PinDensity.Capacity

/-! Total mass at tolerances at least a constant times the occupied-set threshold. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LaunchCost
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Background
open DatedPin (Pin factor)
open Returns (Weights Threshold Buffered returnCondition Subpower)
open MarkPins (enlarged)
variable {W : Weights} {a T t N H q p R C c A M D η L : ℝ} {F : FlowData a T}
  {S : Threshold W (Initial.law F.extended)} {n : ℕ}
  {Y : Set Pin} {u : Pin}
attribute [local irreducible] Density.move

def box (T A D C q : ℝ) : Set Pin :=
  closedBall 0 D ×ˢ Icc (-A) T ×ˢ closedBall 0 (C*q)

def size (T A D C : ℝ) :=
  volume.real (closedBall (0:PhasePoint) D)*((T+A)*(unitBallVolumeR3*C^3))

lemma size_nn (tp : 0 ≤ T) (ap : 0 ≤ A) (D : ℝ) (cp : 0 ≤ C) : 0 ≤ size T A D C := by
  unfold size
  positivity [unitBallVolumeR3_nonneg]

lemma volume_box (tp : 0 ≤ T) (ap : 0 ≤ A) (D : ℝ) (cp : 0 ≤ C) (qp : 0 < q) :
    volume (box T A D C q) = ENNReal.ofReal (size T A D C*q^3) := by
  have e : volume (closedBall (0:PhasePoint) D) =
      ENNReal.ofReal (volume.real (closedBall (0:PhasePoint) D)) :=
    (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
  rw [box,Measure.volume_eq_prod,Measure.prod_prod,e,
    show (volume : Measure (ℝ × R3)) = volume.prod volume from rfl,Measure.prod_prod,
    Real.volume_Icc,sub_neg_eq_add,IntervalBackground.volume_closedBall_R3 _ (by positivity),
    ←ENNReal.ofReal_mul (add_nonneg tp ap),←ENNReal.ofReal_mul measureReal_nonneg]
  unfold size
  congr 1
  ring

theorem broad (S : Threshold W (Initial.law F.extended)) (D : ℝ)
    (ap : 0 ≤ A) (cp : 1 ≤ C) (lp : 0 < L) (ep : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ q p : ℝ, 0 < q → q ≤ 1 → S.s n ≤ L*p →
      volume (box T A D C q) ≤ ENNReal.ofReal ((n:ℝ)^η*q*p^2) := by
  let b := size T A D C
  have t := Initial.ends F
  have k := zero_le_one.trans cp
  have bn : 0 ≤ b := size_nn t ap D k
  have z := S.slow.mul S.slow fun n => (inv_pos.mpr (S.pos n)).le
  have u := (Subpower.const (b*L^2)).mul z fun n => mul_self_nonneg _
  filter_upwards [u η ep] with n y q p qp qu i
  have sp := S.pos n
  have pp := pos_of_mul_pos_right (sp.trans_le i) lp.le
  rw [volume_box t ap D k qp]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ b*q*1^2 := by
      change b*q^3 ≤ _
      rw [show b*q^3=b*q*q^2 by ring]
      gcongr
    _ ≤ b*q*(L*p/S.s n)^2 := by
      have w : 1 ≤ L*p/S.s n := (one_le_div sp).mpr i
      gcongr
    _ = b*L^2*((S.s n)⁻¹*(S.s n)⁻¹)*q*p^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right y qp.le) (sq_nonneg _)

end
end CoulombR12.LaunchCost
