import CoulombR12.CutCharges.Coefficient

/-! Absorb the choices of one bad cut per group into a fixed power of the number of vertices. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.CutCharges
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph
open scoped RealInnerProductSpace Interval
variable {a b L δ R A q : ℝ}
set_option synthInstance.maxSize 8192

def base (K M : ℝ≥0∞) (A : ℝ) := max 1 (5*ENNReal.ofReal A*ENNReal.ofReal A*K) * M

lemma base_finite {K M : ℝ≥0∞} (kf : K < ⊤) (mf : M < ⊤) (A : ℝ) :
    base K M A < ⊤ := by
  apply ENNReal.mul_lt_top _ mf
  exact max_lt ENNReal.one_lt_top (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top) kf)

lemma collect (K M : ℝ≥0∞) (q : ℝ) (ap : 0 ≤ A) (lp : 0 < L)
    {j k : ℕ} (jk : j ≤ k) :
    (5:ℝ≥0∞)^j *
       ((ENNReal.ofReal (A*L^q)*ENNReal.ofReal (A*L^q)*K*ENNReal.ofReal δ)^j * M^k) ≤
    base K M A ^ k * ENNReal.ofReal (L^(2*q)*δ)^j := by
  let v := (5:ℝ≥0∞)*ENNReal.ofReal A*ENNReal.ofReal A*K
  have eq : (5:ℝ≥0∞) * (ENNReal.ofReal (A*L^q)*ENNReal.ofReal (A*L^q)*K*ENNReal.ofReal δ)
      = v * ENNReal.ofReal (L^(2*q)*δ) := by
    rw [ENNReal.ofReal_mul ap,ENNReal.ofReal_mul (by positivity),two_mul,
      Real.rpow_add lp,ENNReal.ofReal_mul (by positivity)]
    unfold v
    ac_rfl
  have p : v^j ≤ max 1 v ^ k := (pow_le_pow_left' (le_max_right _ _) j).trans
    (pow_le_pow_right₀ (le_max_left 1 v) jk)
  rw [←mul_assoc,←mul_pow,eq,mul_pow v,base,mul_pow (max 1 v) M k,mul_right_comm]
  exact mul_le_mul_left (mul_le_mul_left p _) _

end
end CoulombR12.CutCharges
