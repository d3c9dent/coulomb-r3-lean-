import CoulombR12.Dates.Intense
import CoulombR12.Tree.Field

/-! Direct proof of cycle:theta from the upper physical weight, with the logarithm and dyadic constants explicit. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CyclePowers
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
open CoulombR12.Tree (μ₀ μ₁ ι₀)
variable {n : ℕ} {P : GroupSystem n} {e : LocalEdge P} {B : VlasovBackground}
    {cal : Calibration B} {N M C K Q q x y b μ δ ι : ℝ}

lemma quotient (np : 0 < N) (cn : 0 ≤ C) (qp : 0 < Q)
    (small : q ≤ Q) (qn : 0 ≤ q)
    (bound : N^M ≤ C*(N*q^2*x^2)) (xn : 0 ≤ x) (ang : x ≤ N^(-2*ι)) :
    N^(-(1/2:ℝ))*N^(M/2)/Q ≤ Real.sqrt C*N^(-2*ι) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt cn,←Real.rpow_mul_natCast np.le,
    ←Real.rpow_mul_natCast np.le,show -(1/2:ℝ)*(↑(2:ℕ):ℝ) = -1 by norm_num,
    show M/2*(↑(2:ℕ):ℝ) = M by push_cast;ring,Real.rpow_neg_one]
  rw [div_le_iff₀ (by positivity),inv_mul_le_iff₀ np]
  refine bound.trans ?_
  calc
    _ ≤ C*(N*Q^2*(N^(-2*ι))^2) := by gcongr
    _ = _ := by ring

theorem theta (A : Graph.Settings) (n₃ : 3 ≤ P.N) (ap : cal.Applies e)
    (kp : 0 < K) (hi : P.N^M ≤ K * Dates.mass B A e)
    (speed : e.initialScale ≤ Q) (small : angle e ≤ P.N^(-2*ι₀)) :
    P.N^(-(1/2:ℝ))*P.N^(M/2)/Q ≤
      Real.sqrt (K*Dates.cost cal A*Real.log P.N) * P.N^(-2*ι₀) := by
  have h := Dates.mass_upper A n₃ ap
  obtain ⟨f,eq,_⟩ := ap
  have qp : 0 < e.initialScale := eq ▸ f.hQ
  have cp : 0 < Dates.cost cal A := by
    unfold Dates.cost Calibration.qf
    positivity [B.hT,cal.pos2,cal.pos3,cal.hp,zero_lt_one.trans_le cal.cq,cal.cp,A.ap]
  have l := log_pos_of_three_le n₃
  refine quotient P.hN (by positivity) (qp.trans_le speed) speed qp.le ?_ ?_ small
  · refine hi.trans ((mul_le_mul_of_nonneg_left h kp.le).trans_eq ?_)
    rw [from_weight f eq,Profile.Wscale,eq,show f.p = impact e from rfl]
    ring
  unfold angle pulseTheta
  positivity [P.hN,f.p_pos,show 0 < impact e from f.p_pos]

end
end CoulombR12.CyclePowers
