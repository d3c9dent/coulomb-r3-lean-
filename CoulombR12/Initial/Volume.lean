import CoulombR12.Initial.Events

/-! Upper estimates on outer probabilities. A flight event can be
enlarged to a measurable set of the same volume before pulling it back. -/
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


theorem pair_density (B : IntervalBackground) (m : MeasurableSet E) :
    ((law B).prod (law B)) E ≤ ENNReal.ofReal (B.Cf^2) * volume E := by
  have v := (B.hf_meas 0).ennreal_ofReal
  have l (z : PhasePoint) : ENNReal.ofReal (B.f 0 z) ≤ ENNReal.ofReal B.Cf :=
    ENNReal.ofReal_le_ofReal (B.hf_bound _ ⟨le_rfl,B.hT.le⟩ z)
  rw [law,phaseDensity,prod_withDensity v v,← Measure.volume_eq_prod,withDensity_apply _ m,
    ← Measure.restrict_apply_univ (μ:=volume) E,← lintegral_const]
  exact lintegral_mono (fun z => (mul_le_mul (l z.1) (l z.2) bot_le bot_le).trans_eq
    (by rw [sq,ENNReal.ofReal_mul B.hCf.le]))

theorem by_volume (B : IntervalBackground) (ij : i ≠ j) (g : volume E ≠ ⊤) :
    (samples B (Fin n)).real {y | (y i,y j) ∈ E} ≤ B.Cf^2 * volume.real E := by
  let A := toMeasurable volume E
  have m : MeasurableSet A := measurableSet_toMeasurable _ _
  refine (measureReal_mono (μ:=samples B (Fin n))
    (show {y : State n | (y i,y j) ∈ E} ⊆ {y | (y i,y j) ∈ A} from
      fun _ h => subset_toMeasurable _ _ h)).trans ((pair_cost B ij m).le.trans ?_)
  have l := pair_density B m
  have eq : volume A = volume E := measure_toMeasurable _
  rw [eq] at l
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top g) l
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] at h
  exact h

theorem one_volume (B : IntervalBackground) (g : volume U ≠ ⊤) :
    (law B).real U ≤ B.Cf * volume.real U := by
  have e : volume (toMeasurable volume U) = volume U := measure_toMeasurable _
  refine (measureReal_mono (subset_toMeasurable volume U)).trans
    ((density B (measurableSet_toMeasurable _ _) (e ▸ g)).trans_eq ?_)
  rw [Measure.real,e]
  rfl

end
end CoulombR12.Initial
