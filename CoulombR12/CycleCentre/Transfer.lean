import CoulombR12.CycleCentre.Bounds

/-! Average the relocated invoice back to the original tree root. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleCentre
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

set_option linter.unusedSectionVars false
open Interior (size size_center)
open Projection (Hull)
variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {R S : Set (PhasePoint × (PhasePoint × Y))} {u : Set (PhasePoint × Y)}
    {f : PhasePoint × Y → ℝ≥0∞} {g : PhasePoint × (PhasePoint × Y) → ℝ≥0∞}
    {D C r : ℝ≥0∞} {t : ℝ} {p z : PhasePoint} {y : Y}

def back (t : ℝ) (R : Set (PhasePoint × PhasePoint × Y)) (f : PhasePoint × Y → ℝ≥0∞)
    (s : PhasePoint × Y) :=
  (size t)⁻¹ * ∫⁻ p, weigh R f (p,s)

lemma back_m (m : MeasurableSet R) (mf : Measurable f) :
    Measurable (back t R f) :=
  measurable_const.mul (weigh_m m mf).lintegral_prod_left'

lemma transfer (h : Hull (volume.prod (volume.prod ν)) S R) (tp : 0 < t) (mf : Measurable f)
    (a : ∀ p y, volume {z | (p,z,y) ∈ S} ≤ size t * C) (bound : Allows ν S f D) :
    (∫⁻ s, back t R f s ∂(volume.prod ν)) ≤ C * D := by
  have m := weigh_m h.meas mf
  unfold back
  rw [lintegral_const_mul _ m.lintegral_prod_left',
    ←lintegral_prod_symm _ m.aemeasurable]
  refine (mul_le_mul' le_rfl (cost h mf a bound)).trans_eq ?_
  rw [mul_assoc,ENNReal.inv_mul_cancel_left (show size t ≠ 0 from (measure_closedBall_pos volume (0:PhasePoint) tp).ne')
    measure_closedBall_lt_top.ne]

lemma credit (b : PhasePoint) (x : PhasePoint × Y) (tp : 0 < t)
    (v : ∀ p ∈ closedBall b t, (p,x) ∈ R ∧ r ≤ f (p,x.2)) :
    r ≤ back t R f x := by
  have a : size t * r ≤ ∫⁻ p, weigh R f (p,x) := by
    rw [←size_center b,mul_comm,←setLIntegral_const]
    refine le_trans ?_ (setLIntegral_le_lintegral (closedBall b t) _)
    refine setLIntegral_mono' isClosed_closedBall.measurableSet ?_
    intro p hp
    rw [weigh,indicator_of_mem (v p hp).1]
    exact (v p hp).2
  rw [back]
  refine le_trans ?_ (mul_le_mul' le_rfl a)
  rw [ENNReal.inv_mul_cancel_left (show size t ≠ 0 from (measure_closedBall_pos volume (0:PhasePoint) tp).ne')
    measure_closedBall_lt_top.ne]

end
end CoulombR12.CycleCentre
