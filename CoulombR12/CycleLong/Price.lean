import CoulombR12.CycleLong.Transport

/-! Spatial cancellation with an optional loss for one prescribed acceleration. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleLong
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal
open CoulombR3.Section2.Background
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}
open Returns.Chart (Twin Dates gap record record_of_hit record_meas record_finite)
variable {D B η κ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ} {z : Twin}

def Price (P : Density T) (K : Set PhasePoint) (a d D B η : ℝ) (n : ℕ) :=
  ∀ (H : Force T) (L p q r u : ℝ),
    H.cost ≤ 1 → 1 ≤ L → H.cost ≤ L*r →
    0 < p → p ≤ D → 0 < q → (n:ℝ)^(-B) ≤ r → 0 < u →
    (∫⁻ t in far a T d p q r u, energy K (orbit P H) p q r u t) ≤
      ENNReal.ofReal ((n:ℝ)^η * L^3 / (q*u)^3)

def factor (w : ℝ) := 4*w^3*(w+1)^3 / (4096*unitBallVolumeR3^3)

lemma divide {L w j k M : ℝ}
    (wp : 4 < w) (lp : 1 ≤ L) (pp : 0 < p) (qp : 0 < q)
    (rp : 0 < r) (up : 0 < u) (h : 0 ≤ M) (b : M ≤ L*r)
    (jn : 0 < j) (bill : factor w * j ≤ k) :
    top p q * top r u * (4 * ENNReal.ofReal
      ((w*p)^3 * unitBallVolumeR3 * (j * (w*r+M)^3))) ≤ ENNReal.ofReal (k*L^3/(q*u)^3) := by
  have := IntervalBackground.unitBallVolumeR3_pos
  have a := cp (show 0 < 2*p by positivity) (show 0 < 2*q by positivity)
  have e := cp (show 0 < 2*r by positivity) (show 0 < 2*u by positivity)
  have w₀ : 0 < w := by linarith
  have l₀ : 0 < L := by linarith
  have y : w*r+M ≤ (w+1)*L*r := by
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lp w₀.le) rp.le]
  unfold top mass
  rw [← ENNReal.ofReal_inv_of_pos a,← ENNReal.ofReal_inv_of_pos e,
      show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (content (2*p) (2*q))⁻¹ * (content (2*r) (2*u))⁻¹ *
        (4 * ((w*p)^3 * unitBallVolumeR3 * (j * ((w+1)*L*r)^3))) := by gcongr
    _ = (factor w*j) * L^3 / (q*u)^3 := by
      unfold factor content
      field_simp
      ring
    _ ≤ _ := by gcongr

lemma record_upper (F : FlowData a T) (H : Force T) (R : ℝ)
    (m : IsCompact K) (pp : 0 < p) (bound : p ≤ D)
    (c : ∀ (x y : Offset (widen F.toDensity * D)),
      (Returns.tests T R (d/2)).real (Returns.Overlap.common
        (flight F.toDensity H x m.measurableSet)
        (flight F.toDensity H y m.measurableSet) (widen F.toDensity*r)) ≤
          (n:ℝ)^η * (widen F.toDensity*r+H.cost)^3) :
    volume (mark F.toDensity H K R d p r) ≤ ENNReal.ofReal
      ((widen F.toDensity*p)^3 * unitBallVolumeR3 * ((n:ℝ)^η * (widen F.toDensity*r+H.cost)^3)) := by
  have w : 0 < widen F.toDensity := by linarith [big F]
  have b := mul_le_mul_of_nonneg_left bound w.le
  have e := mul_pos w pp
  unfold mark
  rw [← ENNReal.ofReal_toReal (record_finite F.toDensity H H m.measurableSet R (d/2)
    (widen F.toDensity*p) (widen F.toDensity*r))]
  apply ENNReal.ofReal_le_ofReal
  apply Returns.Chart.record_cost F.toDensity H H m.measurableSet e.le
  intro x hx
  rw [Returns.Chart.fits_fibre F.toDensity H H m.measurableSet _
    ((mem_ball_zero_iff.mp hx).le.trans b) (e.le.trans b)]
  exact c _ _

end
end CoulombR12.CycleLong
