import CoulombR12.AngleDetails.Scalar

/-! A uniform upper bound for w at speed Q, with the physical amplitude obtained exactly from the angle. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.AngleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k}
  {N Q θ A B C D c x y z t M T Tbar R L W ε d w U V : ℝ}
set_option synthInstance.maxSize 8192

variable (F : Profile P i j)

lemma scale :
    F.Wscale = P.N * F.Q^2 * pulseTheta P.N F.p F.Q ^ 2 := by
  unfold Profile.Wscale pulseAmp pulseTheta
  field_simp [P.hN,F.hQ,F.p_pos]

lemma weight (tp : 0 < T) (ap : 0 < A) (hn : 3 ≤ P.N) (hs : P.t₁ ≤ T)
    (pr : F.p ≤ R) (cap : pulseTheta P.N F.p F.Q ≤ θ) :
    P.totalWeight i j T A ≤
      (((F.Cq/F.c)^2+(2/T)*F.K₂*R + F.qFactor*F.K₃*(2+Real.log F.Cq)^2)/A*θ^2) *
        Real.log P.N * (P.N * F.Q^2) := by
  have np := P.hN
  have pp := F.p_pos
  have qp := F.hQ
  have f₁ := F.qFactor_pos
  have f₂ := F.pos₂
  have f₃ := F.pos₃
  have cp := F.hc
  have rp := pp.trans_le pr
  have lp := log_pos_of_three_le hn
  have θp : 0 < pulseTheta P.N F.p F.Q := by unfold pulseTheta; positivity
  have h := F.totalWeight_upper tp ap hn hs pr
  rw [scale] at h
  apply h.trans
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ θp.le cap 2)
      (show 0 ≤ P.N * F.Q ^ 2 by positivity)) (by positivity)).trans_eq ?_
  ring

include F in
lemma nonnegative (tp : 0 < T) (ap : 0 < A) (hn : 3 ≤ P.N) (hs : P.t₁ ≤ T) :
    0 ≤ P.totalWeight i j T A := by
  have hp := F.hC
  have qp := zero_lt_one.trans_le F.hCq
  have fp := F.qFactor_pos
  have wp := F.Wscale_pos
  have lp := log_pos_of_three_le hn
  exact le_trans (by positivity) (F.totalWeight_lower tp ap hn hs)

end
end CoulombR12.AngleDetails
