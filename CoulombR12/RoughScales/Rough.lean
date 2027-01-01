import CoulombR12.Route.Rates

/-! Launch comparison with no very large incident weight, the little-o in launch:rough. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RoughScales
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Asymptotics
open Route (h₀ coarse)
variable {N : ℝ}

/-- A common logarithmic envelope may multiply both errors. -/
theorem rough (C : ℝ) :
    (fun N : ℝ => (1+Real.log N)^C *
      (N^(-(1/2:ℝ)) * N^((1-h₀)/2) + N^(-(1/10:ℝ)))) =o[atTop] coarse := by
  have hp : 0 < h₀/4 := by norm_num [h₀]
  let a := Real.exp 1
  have ap : 0 < a := Real.exp_pos _
  have top : Tendsto (fun N : ℝ => a*N) atTop atTop := tendsto_id.const_mul_atTop ap
  apply isLittleO_iff.mpr
  intro ε ep
  have q := (isLittleO_log_rpow_rpow_atTop C hp).bound
    (div_pos (half_pos ep) (Real.rpow_pos_of_pos ap (h₀/4)))
  filter_upwards [top.eventually q,eventually_ge_atTop (1:ℝ)] with N h n
  have np := zero_lt_one.trans_le n
  have k := Real.log_nonneg n
  have l : Real.log (a*N) = 1+Real.log N := by rw [Real.log_mul ap.ne' np.ne',Real.log_exp]
  have t : (1+Real.log N)^C ≤ ε/2*N^(h₀/4) := by
    change ‖Real.log (a*N)^C‖ ≤ ε/2/a^(h₀/4) * ‖(a*N)^(h₀/4)‖ at h
    rw [l,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
      Real.mul_rpow ap.le np.le,← mul_assoc,div_mul_cancel₀ _ (by positivity)] at h
    exact h
  have s : N^(-(1/10:ℝ)) ≤ N^(-(h₀/2)) :=
    Real.rpow_le_rpow_of_exponent_le n (by norm_num [h₀])
  unfold coarse
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    ← Real.rpow_add np,show -(1/2:ℝ)+(1-h₀)/2 = -(h₀/2) by ring]
  calc
    _ ≤ ε/2*N^(h₀/4) * (N^(-(h₀/2))+N^(-(h₀/2))) :=
      mul_le_mul t (add_le_add le_rfl s) (by positivity) (by positivity)
    _ = ε*(N^(h₀/4) * N^(-(h₀/2))) := by ring
    _ = _ := by rw [← Real.rpow_add np,show h₀/4 + -(h₀/2) = -(h₀/4) by ring]

theorem nat_rough (C : ℝ) :
    (fun n : ℕ => (1+Real.log n)^C *
      ((n:ℝ)^(-(1/2:ℝ)) * (n:ℝ)^((1-h₀)/2) + (n:ℝ)^(-(1/10:ℝ)))) =o[atTop]
    (fun n => (n:ℝ)^(-(h₀/4))) :=
  (rough C).comp_tendsto tendsto_natCast_atTop_atTop

end
end CoulombR12.RoughScales
