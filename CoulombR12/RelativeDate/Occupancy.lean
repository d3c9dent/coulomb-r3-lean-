import CoulombR12.RelativeDate.Holds

/-! Integrated time saved by the relative speed bound for a separated return. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RelativeDate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Returns (Force Weights Threshold growth growth_pos growth_one Buffered)
open Returns.Chart (Twin gap gap_move record record_of_hit record_meas record_finite one_extra_dates)
attribute [local irreducible] Density.move Force.go
variable {a T D R r s t u q p Q M C d B τ c : ℝ}
    {n : ℕ} {P : Density T} {H G : Force T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {z : Twin} {F : FlowData a T}
open DatedForce (Visit Speed Screen delay delay_pos speed divide folded data)
variable {U L : ℝ}

lemma occupancy (v : Speed P H K R) (rp : 0 < U) (dp : 0 < d)
    (pp : 0 < p) (qp : 0 < q) (qu : q ≤ Q) (m : MeasurableSet K) :
    volume (Test P H K d p q (2*U*Q)) ≠ ⊤ ∧
      delay d U*(q/Q) * volume.real (Test P H K d p q (2*U*Q)) ≤
      volume.real (record P H 0 K R (d/2) (2*p) (2*q)) := by
  have i := Returns.Chart.assoc Twin ℝ ℝ
  have l := record_meas P H 0 m R (d/2) (2*p) (2*q)
  have u : volume (Screen P H K R d p q) =
      volume (record P H 0 K R (d/2) (2*p) (2*q)) := i.measure_preimage l.nullMeasurableSet
  have j : MeasurableSet (Screen P H K R d p q) := l.preimage i.measurable
  have b := u.trans_ne (record_finite P H 0 m R (d/2) (2*p) (2*q))
  have y : volume.real (Screen P H K R d p q) =
      volume.real (record P H 0 K R (d/2) (2*p) (2*q)) := congrArg ENNReal.toReal u
  rw [←y]
  apply Returns.occupancy_cost (ν:=volume) (ν₀:=volume) j b (mul_pos (delay_pos dp rp) (div_pos qp (qp.trans_le qu)))
  rintro ⟨z,s⟩ e
  obtain ⟨a,b,h,t⟩ := holds v rp dp pp qp qu e
  have sub : Prod.mk (z,s) ⁻¹' Screen P H K R d p q ⊆ Icc 0 T := fun _ w => w.2.2.1.2.2
  have f := (measure_mono (μ:=volume) sub).trans_lt isCompact_Icc.measure_lt_top
  refine le_trans ?_ (measureReal_mono t f.ne)
  rw [Real.volume_real_Icc]
  exact h.trans (le_max_left ..)

end
end CoulombR12.RelativeDate
