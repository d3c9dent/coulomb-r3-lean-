import CoulombR12.ForecastMarks.Radius

/-! Transfer both conditional volume estimates to the initial probability, keeping the same P and a common constant. -/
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

def fee (F : FlowData a T) (R : ℝ) := F.extended.Cf * Initial.price F R

theorem nonnegative (F : FlowData a T) (R : ℝ) : 0 ≤ fee F R :=
  mul_nonneg F.extended.hCf.le (price_nn F R)

theorem first (F : FlowData a T) (z : PhasePoint) (hn : 0 < N) (hq : 0 < Q)
    (rh : 1 ≤ R) (kr : K ⊆ closedBall 0 R) :
    (law F.extended).real (branch F N shift K Q z) ≤
      fee F R * (Fan.scale N / Real.sqrt Q)^2 * Q^4 := by
  obtain ⟨m,h⟩ := ordinary_cap (ψ:=shift) F z hn hq rh kr
  have c := F.extended.hCf.le
  apply (one_volume F.extended m).trans
  apply (mul_le_mul_of_nonneg_left h c).trans
  rw [square hn,div_pow,Real.sq_sqrt hq.le, fee]
  calc
    _ ≤ F.extended.Cf * (Initial.price F R * Fan.scale N ^ 2 * Q^3) := by
      gcongr
      exact le_max_left ..
    _ = _ := by field_simp

theorem second (F : FlowData a T) (rh : 1 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : ℝ, (n:ℝ)^(-ud) < Q → Q ≤ 1 →
    ∀ K K' : Set PhasePoint, K ⊆ closedBall 0 R → ∀ L D k z, Parent F K K' L D k n z →
      (law F.extended).real (branch F n shift K Q z) ≤
        fee F R * (Fan.scale n / Real.sqrt Q)^2 * Q * (n:ℝ)^(-regularity) := by
  filter_upwards [fits F small.2,eventually_ge_atTop (1:ℕ)] with n fit hn Q h u K K' kr L D k z p
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans_le l
  have qp := (Real.rpow_pos_of_pos np _).trans h
  obtain ⟨m,a⟩ := improved_cap F l small.1 ((cutoff_le l).trans h.le) u rh kr (fit Q h.le) p
  have c := F.extended.hCf.le
  apply (one_volume F.extended m).trans
  apply (mul_le_mul_of_nonneg_left a c).trans
  rw [square np,div_pow,Real.sq_sqrt qp.le, fee]
  change F.extended.Cf * (secondFee F R * Fan.scale n ^ 2 * (n:ℝ)^(-regularity)) ≤ _
  calc
    _ ≤ F.extended.Cf * (Initial.price F R * Fan.scale n ^ 2 * (n:ℝ)^(-regularity)) := by
      gcongr
      exact le_max_right ..
    _ = _ := by field_simp

end
end CoulombR12.ForecastMarks
