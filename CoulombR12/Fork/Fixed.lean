import CoulombR12.Fork.Box

/-! Unweighted launch-time and relative-velocity mass at a fixed observation time, uniform in all spatial translations. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fork
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
variable {l : Launch} {E : Set Launch}

def density (P : Density T) (D R : ℝ) :=
  dwell (D + P.M*T) * (1+growth P)^3 * (limit P D R)^3 * unitBallVolumeR3

lemma density_nn (P : Density T) (dn : 0 ≤ D) (rn : 0 ≤ R) (tn : 0 ≤ T) :
    0 ≤ density P D R := by
  have := growth_pos P
  have := P.m_nonneg
  have := unitBallVolumeR3_nonneg
  unfold density dwell limit
  positivity

lemma ball_eq (x : R3) (pn : 0 ≤ p) :
    volume (ball x p) = ENNReal.ofReal (p^3*unitBallVolumeR3) := by
  rw [←volume_real_ball_R3 x pn,ofReal_measureReal measure_ball_lt_top.ne]

lemma fixed_volume (P : Density T) (h : Parent T D X) (ht : t ∈ Icc 0 T)
    (pp : 0 < p) (rp : 0 < r) (ru : r ≤ 1) (rn : 0 ≤ R) (x y : R3) :
    volume (ticket P X x R p r t y) ≤ ENNReal.ofReal (density P D R * p / r^2) := by
  have dn := h.nn
  have tn := ht.1.trans ht.2
  have m := P.m_nonneg
  have u := unitBallVolumeR3_nonneg
  have g := growth_pos P
  have v : 0 ≤ limit P D R := by unfold limit; positivity
  have b : 0 ≤ dwell (D+P.M*T) := by unfold dwell; positivity
  rw [← ENNReal.mul_le_mul_iff_right (measure_ball_pos volume (0:R3) pp).ne' measure_ball_lt_top.ne]
  refine (thick P h ht pp rp ru x y R).trans_eq ?_
  rw [zone,Measure.volume_eq_prod,Measure.prod_prod,ball_eq _ pp.le,ball_eq _ (by positivity),
    ball_eq _ v,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold density
  ring

end
end CoulombR12.Fork
