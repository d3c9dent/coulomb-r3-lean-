import CoulombR12.ForecastMarks.Radius
import CoulombR12.Initial.Split

/-! At the slow cutoff the full phase ball already pays for the desired gain. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForecastMarks
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background
open Passages Passages.Marks Initial Fan
open scoped Initial
variable {a T N Q R L D : ℝ} {K K' : Set PhasePoint} {z : PhasePoint} {n k : ℕ}
    {F : FlowData a T}
set_option synthInstance.maxSize 8192

lemma weak_power (hn : 1 < N) :
    cutoff N shift < 1 ∧ cutoff N shift ^ 6 ≤ Fan.scale N ^ 2 * N^(-3*ud) := by
  have np := zero_lt_one.trans hn
  have e := small.2
  unfold ud at e
  constructor
  · exact Real.rpow_lt_one_of_one_lt_of_neg hn
      (show -(1/3:ℝ)+10*shift < 0 by linarith)
  rw [←square np,cutoff,←Real.rpow_mul_natCast np.le,←Real.rpow_add np]
  apply Real.rpow_le_rpow_of_exponent_le hn.le
  push_cast
  unfold ud
  linarith

theorem slow (F : FlowData a T) (z : PhasePoint) (hn : 1 < N) :
    (law F.extended).real (near N shift z) ≤
      toll F.extended * Fan.scale N ^ 2 * N^(-3*ud) := by
  have q := weak_power hn
  rw [mul_assoc]
  exact (slow_bound F.extended z (cutoff_pos (zero_lt_one.trans hn) shift).le q.1).trans
    (mul_le_mul_of_nonneg_left q.2 (toll_nonneg _))

end
end CoulombR12.ForecastMarks
