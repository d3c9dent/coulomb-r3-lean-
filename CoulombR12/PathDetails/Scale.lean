import CoulombR12.Fan.Scales
import CoulombR12.Initial.Free

/-! Exponent margins for the 300 possible lengths. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Fan
variable {N K c s p Q τ a b L R C A B D d x y z : ℝ}
set_option synthInstance.maxSize 8192

open Initial (ud regularity)

def fanExp := -(1/2 : ℝ) + 3*γ₀

lemma scale_power (np : 0 < N) (j : ℕ) :
    (N * Fan.scale N ^ 2) ^ j = N ^ (6*γ₀*j) := by
  have e : N * Fan.scale N ^ 2 = N ^ (6*γ₀) := by
    unfold Fan.scale
    rw [←Real.rpow_mul_natCast np.le]
    conv => lhs; lhs; rw [←Real.rpow_one N]
    rw [←Real.rpow_add np]
    congr 1
    push_cast
    ring
  rw [e,Real.rpow_mul_natCast np.le]

lemma root (np : 0 < N) : Real.sqrt (Fan.scale N) = N ^ (fanExp/2) := by
  rw [Real.sqrt_eq_rpow, Fan.scale, ← Real.rpow_mul np.le]
  congr 1
  unfold fanExp
  ring

lemma room (j : ℕ) (hj : j ≤ 300) :
    6*γ₀*j + fanExp/2 < -(1/7 : ℝ) ∧ 6*γ₀*j + fanExp + 1/3 < -(1/7 : ℝ) ∧
    6*γ₀*j + fanExp/2 < -η/5 ∧ 6*γ₀*j + -2*ud < -η/5 ∧
    6*γ₀*j + (2*ud-regularity) < -η/5 := by
  have h : (j:ℝ) ≤ 300 := by exact_mod_cast hj
  refine ⟨?_,?_,?_,?_,?_⟩ <;> norm_num [fanExp,γ₀,η,ud,regularity] <;> linarith

end
end CoulombR12.PathDetails
