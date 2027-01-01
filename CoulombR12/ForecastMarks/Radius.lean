import CoulombR12.Initial.Conditional
import CoulombR12.Initial.Volume
import CoulombR12.PathDetails.Speed

/-! Choose the mark exponent giving exactly P=b/√Q on the selected fan scale. -/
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

def shift := 3*γ₀

lemma small : 0 < shift ∧ shift ≤ ud := by
  unfold shift γ₀ ud
  norm_num

lemma square (hn : 0 < N) : N^(-1+2*shift) = Fan.scale N ^ 2 := by
  rw [Fan.scale, ←Real.rpow_mul_natCast hn.le]
  congr 1
  push_cast
  unfold shift
  ring

theorem radius (hn : 0 < N) (hq : 0 < Q) :
    wide N shift Q = Fan.scale N / Real.sqrt Q := by
  have w := wide_pos (d:=shift) hn hq
  have s : 0 < Fan.scale N := Real.rpow_pos_of_pos hn _
  apply (sq_eq_sq₀ w.le (by positivity)).mp
  rw [wide_sq hn hq, square hn, div_pow,Real.sq_sqrt hq.le]

lemma cutoff_le (h : 1 ≤ N) : cutoff N shift ≤ N^(-ud) := by
  apply Real.rpow_le_rpow_of_exponent_le h
  have e := small.2
  unfold ud at *
  linarith

theorem physical (F : FlowData a T) (z : PhasePoint) (hn : 0 < N) (hq : 0 < Q)
    (rh : 1 ≤ R) (kr : K ⊆ closedBall 0 R) :
    branch F N shift K Q z ⊆ LaunchTest.marked F.toDensity K z (lag F)
      (Fan.scale N / Real.sqrt Q) (4*R*Q) := by
  rw [←radius hn hq]
  exact branch_sub F z hn hq rh kr

end
end CoulombR12.ForecastMarks
