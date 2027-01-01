import CoulombR12.SingularTimes.Small

/-! Uniform short length and separation constants. The choice is independent of the trajectory and of the radius. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingularTimes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval
open Singular (Mat sigma basis)
variable {a b c d q r s t L H C K T δ : ℝ} {x y u v : R3} {J E : Set ℝ}
  {B V : ℝ → Mat}
set_option synthInstance.maxSize 8192

structure Scale (c C L δ K q : ℝ) : Prop where
  dp : 0 < δ
  kp : 0 < K
  qp : 0 < q
  small : δ ≤ 1
  low : 1 ≤ K * (c/2)
  diag : 8*q = c^2
  length : C*L*δ ≤ q/2
  gain : 2*C ≤ q/2*K

lemma constants (cp : 0 < c) (cn : 0 ≤ C) (ln : 0 ≤ L) :
    ∃ δ K q, Scale c C L δ K q := by
  let q := c^2/8
  have p : 0 < q := by unfold q;positivity
  let δ := min 1 (q/2 / (C*L+1))
  let K := max (1/(c/2)) (2*C/(q/2))
  have dp : 0 < δ := by unfold δ;positivity
  have kp : 0 < K := by unfold K;positivity
  refine ⟨δ,K,q,dp,kp,p,min_le_left ..,?_,by unfold q;ring,?_,?_⟩
  · exact (div_le_iff₀ (by positivity : 0<c/2)).mp (le_max_left ..)
  · exact (mul_le_mul_of_nonneg_right (show C*L ≤ C*L+1 by linarith) dp.le).trans
      ((le_div_iff₀' (by positivity : 0 < C*L+1)).mp (min_le_right ..))
  exact (div_le_iff₀' (by positivity : 0 < q/2)).mp (le_max_right ..)

lemma Scale.radius (g : Scale c C L δ K q) (short : |t-s| ≤ δ) (sep : K*r < |t-s|) :
    r < c/2 := by
  apply lt_of_mul_lt_mul_left _ g.kp.le
  exact sep.trans_le (short.trans (g.small.trans g.low))

end
end CoulombR12.SingularTimes
