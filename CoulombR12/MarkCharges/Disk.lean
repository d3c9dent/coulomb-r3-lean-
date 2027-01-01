import CoulombR12.MarkCharges.Block

/-! A slow pin uses the full disk. For a fast pin only the negative-time interval pays a length term. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.MarkCharges
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open Section2.Particles Orbit Passages Returns Measured
open Passages.Angles (Calibration)
open Initial (ud lag)
variable {n : ℕ} {a σ u Q P R M D C K v : ℝ} {F : FlowData a σ}
    {A : Graph.Settings} {J : Set PhasePoint} {z : PhasePoint}
    {w : Coordinates.Range} {cal : Calibration F.base}
set_option synthInstance.maxSize 8192

open MarkPins (disk sharpPrice cutoffV)

def separatePrice (F : FlowData a σ) (A : Graph.Settings) (R M P Q : ℝ) (n : ℕ) :=
  if Q ≤ (n:ℝ)^(-ud) then (σ+A.Tbar)*area R * Q^2 else
    (M*area R)*(Q*P) + (16*growth F.toDensity)*(LaunchTest.tolerance n / Q)

theorem cheap (A : Graph.Settings) (F : FlowData a σ) (R Q : ℝ) :
    disk (σ- -A.Tbar) (R*Q) = ENNReal.ofReal ((σ+A.Tbar)*area R * Q^2) := by
  rw [disk,sub_neg_eq_add,← ENNReal.ofReal_mul (add_nonneg (Initial.ends F) A.tp.le)]
  congr 1
  unfold area
  ring

theorem window_cost (F : FlowData a σ) (np : 0 < (n:ℝ))
    (qp : 0 < Q) (mp : 0 ≤ M) (small : radius n Q ≤ P) :
    sharpPrice D (R*Q) (window M n Q) (cutoffV F Q) n ≤
      ENNReal.ofReal D * ENNReal.ofReal
        ((M*area R)*(Q*P) + (16*growth F.toDensity)*(LaunchTest.tolerance n / Q)) := by
  have wh : 0 ≤ window M n Q := by unfold window; positivity [Marks.radius_pos np qp]
  have rh := MarkPins.cutoffV_pos F qp
  unfold sharpPrice
  apply mul_le_mul_right
  rw [disk,← ENNReal.ofReal_mul wh,← ENNReal.ofReal_mul (inv_pos.mpr rh).le,
    ← ENNReal.ofReal_add (by positivity [unitBallVolumeR3_nonneg])
      (by unfold LaunchTest.tolerance; positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine add_le_add (le_trans (b:=(M*area R)*(Q*radius n Q)) ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small qp.le)
      (mul_nonneg mp (area_nn R)))) (le_of_eq ?_)
  · apply le_of_eq
    unfold area window
    field_simp
  · rw [cutoffV,inv_div]
    ring

end
end CoulombR12.MarkCharges
