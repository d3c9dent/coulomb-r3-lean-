import CoulombR12.ForceDetails.True

/-! Scale absorption for the true force. Only the term for the larger weights needs a large N. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForceDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem n}
    {R s t a b C D γ β A : ℝ} {i j : Fin n}
    {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}
variable {U H : Finset (Fin n)} {J : Set ℝ}

def cost (B : VlasovBackground) (β C D : ℝ) :=
  bulkTraceConst B β * Real.sqrt ((D+1)*Real.exp (2*C)) + 1
theorem cost_bound (tp : 0 < R) (np : 1 < n) (dp : 0 ≤ D)
    (card : (H.card:ℝ) ≤ (D+1)*n*R^2*probeH n)
    (strong : bulkTraceConst B β * Real.sqrt (probeLog n / n) *
      (Real.exp (2*C)*probeLog n * (n:ℝ)^(β/2)) ≤ R * probeLog n * Real.sqrt (probeH n)) :
    bulkTraceConst B β * Real.sqrt (probeLog n / n) *
      (Real.sqrt (H.card * (Real.exp (2*C)*probeLog n)) +
        (Real.exp (2*C)*probeLog n) * (n:ℝ)^(β/2)) ≤
    cost B β C D * R * probeLog n * Real.sqrt (probeH n) := by
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lp := probeLog_pos np
  have hp := probeH_pos np
  have tc := bulkTraceConst_pos B β
  rw [mul_add,cost,add_mul,add_mul,add_mul,one_mul]
  refine add_le_add ?_ strong
  calc
    _ ≤ bulkTraceConst B β * Real.sqrt (probeLog n / n) *
         Real.sqrt (((D+1)*n*R^2*probeH n) * (Real.exp (2*C)*probeLog n)) := by gcongr
    _ = bulkTraceConst B β * Real.sqrt (((D+1)*Real.exp (2*C))*((R*probeLog n)^2*probeH n)) := by
      rw [mul_assoc,← Real.sqrt_mul (by positivity)]
      congr 2
      field_simp
    _ = _ := by
      rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
      ring

end
end CoulombR12.ForceDetails
