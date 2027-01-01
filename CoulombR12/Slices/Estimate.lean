import CoulombR12.Slices.Volume

/-! A uniform lower difference estimate on a convex chart. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Slices
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {r p K c d : ℝ} {x y : E} {A : U →L[ℝ] E} {H D : Set E}
open Shooting

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ E] in
lemma lower {f : E → R3} {L : E →L[ℝ] R3} {L' : E → E →L[ℝ] R3}
    (k : 0 < K) (i : ∀ x, ‖x‖ ≤ K*‖L (A x)‖)
    (conv : Convex ℝ D)
    (dif : ∀ z ∈ D, HasFDerivWithinAt f (L' z) D z)
    (l : ∀ z ∈ D, ‖L' z - L‖ ≤ 1/(2*K*(1+‖A‖)))
    (y : E) (v w : U) (a : y+A v ∈ D) (b : y+A w ∈ D)
    (u : ‖f (y+A v)‖ ≤ p) (m : ‖f (y+A w)‖ ≤ p) :
    ‖v-w‖ ≤ 4*K*p := by
  have g := conv.norm_image_sub_le_of_norm_hasFDerivWithin_le' dif l b a
  rw [add_sub_add_left_eq_sub,← map_sub] at g
  have h : K*‖f (y + A v) - f (y + A w) - L (A (v - w))‖ ≤ ‖v-w‖/2 := by
    calc
      _ ≤ K*(1/(2*K*(1+‖A‖)) * ((1+‖A‖)*‖v-w‖)) := by
        exact mul_le_mul_of_nonneg_left (g.trans (mul_le_mul_of_nonneg_left
          ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
          (by positivity))) k.le
      _ = _ := by field_simp
  have s := mul_le_mul_of_nonneg_left
    (norm_sub_norm_le (L (A (v-w))) (f (y+A v)-f (y+A w))) k.le
  rw [norm_sub_rev (L (A (v-w)))] at s
  linarith [i (v-w), mul_le_mul_of_nonneg_left
    ((norm_sub_le (f (y+A v)) (f (y+A w))).trans (add_le_add u m)) k.le]

variable [MeasureSpace U] [BorelSpace U] [Measure.IsAddHaarMeasure (volume : Measure U)]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma estimate {f : E → R3} {L : E →L[ℝ] R3} {L' : E → E →L[ℝ] R3}
    (k : 0 < K) (i : ∀ x, ‖x‖ ≤ K*‖L (A x)‖)
    (conv : Convex ℝ D)
    (dif : ∀ z ∈ D, HasFDerivWithinAt f (L' z) D z)
    (l : ∀ z ∈ D, ‖L' z - L‖ ≤ 1/(2*K*(1+‖A‖)))
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hm : MeasurableSet H)
    (sub : H ⊆ closedBall x r) (t : ∀ y ∈ H, y ∈ D ∧ ‖f y‖ ≤ p) :
    r ^ Module.finrank ℝ U * volume.real H ≤
    ((4*K) ^ Module.finrank ℝ U * (1+‖A‖) ^ Module.finrank ℝ E * volume.real (ball (0:E) 1)) *
      r ^ Module.finrank ℝ E * p ^ Module.finrank ℝ U := by
  apply (slice A hm hr (show 0 ≤ 4*K*p by positivity) sub
    (fun y v w hv hw => lower k i conv dif l _ _ _ (t _ hv).1 (t _ hw).1
      (t _ hv).2 (t _ hw).2)).trans
  rw [Measure.addHaar_real_closedBall _ _ (by positivity),mul_pow, mul_pow _ r]
  exact le_of_eq (by ring)

end
end CoulombR12.Slices
