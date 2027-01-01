import CoulombR12.Initial.Sample
import CoulombR12.Returns.Fibres

/-! Position and velocity restrictions with one phase fixed. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}
open Passages.Marks
variable {E : Set Pair} {U : Set PhasePoint}


def rectangle (x : PhasePoint) (r v : ℝ) :=
  closedBall x.1 r ×ˢ closedBall x.2 v
def toll (B : IntervalBackground) := B.Cf * unitBallVolumeR3^2

theorem toll_nonneg (B : IntervalBackground) : 0 ≤ toll B :=
  mul_nonneg B.hCf.le (sq_nonneg _)

theorem rectangle_meas (x : PhasePoint) (r v : ℝ) : MeasurableSet (rectangle x r v) :=
  measurableSet_closedBall.prod measurableSet_closedBall

theorem rectangle_finite (x : PhasePoint) (r v : ℝ) : volume (rectangle x r v) ≠ ⊤ := by
  rw [rectangle,Measure.volume_eq_prod,Measure.prod_prod]
  exact ENNReal.mul_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
    (isCompact_closedBall _ _).measure_lt_top.ne

theorem mem_rectangle : z ∈ rectangle x r v ↔ ‖x.1-z.1‖ ≤ r ∧ ‖x.2-z.2‖ ≤ v := by
  simp only [rectangle,mem_prod,mem_closedBall,dist_comm z.1,dist_comm z.2,dist_eq_norm]

theorem density (B : IntervalBackground) (h : MeasurableSet U) (g : volume U ≠ ⊤) :
    (law B).real U ≤ B.Cf * volume.real U := by
  have m := CharacteristicSample.phaseDensity_apply_le B.toVlasovBackground
    (show (0:ℝ) ∈ Icc 0 B.T from ⟨le_rfl,B.hT.le⟩) h
  have a := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top g) m
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal B.hCf.le] at a
  exact a

theorem cost (B : IntervalBackground) (x : PhasePoint) (rp : 0 ≤ r) (vp : 0 ≤ v) :
    (law B).real (rectangle x r v) ≤ toll B * r^3 * v^3 := by
  refine (density B (rectangle_meas ..) (rectangle_finite x r v)).trans_eq ?_
  rw [rectangle,Measure.volume_eq_prod,measureReal_prod_prod,volume_real_closedBall_R3 _ rp,
    volume_real_closedBall_R3 _ vp,toll]
  ring

theorem conditioned (B : IntervalBackground) (m : MeasurableSet E)
    (h : ∀ x, (law B).real (Prod.mk x ⁻¹' E) ≤ C) : ((law B).prod (law B)).real E ≤ C := by
  obtain ⟨a,b⟩ := Returns.fibre_fubini (μ:=law B) (ν:=law B) m
  rw [b]
  simpa using integral_mono a (integrable_const C) h

def slow (N q : ℝ) := {z : Pair | speed N z.1 z.2 ≤ q}

theorem slow_bound (B : IntervalBackground) (x : PhasePoint) (q : 0 ≤ Q) (small : Q < 1) :
    (law B).real (Prod.mk x ⁻¹' slow N Q) ≤ toll B * Q^6 := by
  have sub : Prod.mk x ⁻¹' slow N Q ⊆ rectangle x Q Q := by
    intro z h
    have u : speed N x z ≤ Q := h
    have g : gap x z + (Real.sqrt (N*‖x.1-z.1‖))⁻¹ ≤ Q :=
      (min_le_iff.mp u).resolve_left small.not_ge
    have a := (le_add_of_nonneg_right (by positivity : 0 ≤ (Real.sqrt (N*‖x.1-z.1‖))⁻¹)).trans g
    exact mem_rectangle.mpr ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans a,
      (le_add_of_nonneg_left (norm_nonneg _)).trans a⟩
  exact (measureReal_mono sub).trans ((cost B x q q).trans_eq (by ring))

end
end CoulombR12.Initial
