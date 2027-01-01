import CoulombR12.BulkDetails.Trace

/-! The coefficient in front of ρ is a constant times L^(-1/5), uniformly along the full time prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.BulkDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem n}
    {R s t a b C D γ β A : ℝ} {i j : Fin n}
    {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}

def coefficient (B : VlasovBackground) (C : ℝ) (n : ℕ) :=
  Real.exp (B.L0*B.T)*C*probeLog n*Real.sqrt (probeH n)*probeH n

theorem three_halves (np : 1 < n) :
    Real.sqrt (probeH n)*probeH n = probeH n ^ (3/2:ℝ) := by
  have h := probeH_pos np
  rw [Real.sqrt_eq_rpow,show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add h,Real.rpow_one]

theorem power (np : 1 < n) :
    coefficient B C n = Real.exp (B.L0*B.T)*C*(probeLog n)^(-(1/5:ℝ)) := by
  have l := probeLog_pos np
  unfold coefficient
  rw [mul_assoc _ (Real.sqrt _),three_halves np,mul_assoc _ (probeLog n)]
  congr 1
  unfold probeH
  rw [←Real.rpow_mul l.le]
  conv_lhs => lhs; rw [←Real.rpow_one (probeLog n)]
  rw [←Real.rpow_add l]
  congr 1
  norm_num

theorem vanishing (B : VlasovBackground) (C : ℝ) :
    Tendsto (coefficient B C) atTop (𝓝 0) := by
  have l : Tendsto (fun n : ℕ => probeLog n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have e := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/5 by norm_num)).comp l).const_mul
    (Real.exp (B.L0*B.T)*C)
  rw [mul_zero] at e
  exact e.congr' ((eventually_gt_atTop 1).mono fun _ h => (power h).symm)

end
end CoulombR12.BulkDetails
