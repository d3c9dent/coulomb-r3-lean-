import CoulombR12.DatedForce.Visit

/-! The second visit pays a time interval, uniformly over the members of the compact launch set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DatedForce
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

lemma occupancy (v : Speed P H K R) (rp : 0 < R) (dp : 0 < d)
    (pp : 0 < p) (qp : 0 < q) (qu : q ≤ 1) (m : MeasurableSet K) :
    volume (Visit P H K d p q) ≠ ⊤ ∧
      delay d R*q * volume.real (Visit P H K d p q) ≤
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
  apply Returns.occupancy_cost (ν:=volume) (ν₀:=volume) j b (mul_pos (delay_pos dp rp) qp)
  rintro ⟨z,s⟩ e
  obtain ⟨a,b,h,t⟩ := holds v rp dp pp qp qu e
  have sub : Prod.mk (z,s) ⁻¹' Screen P H K R d p q ⊆ Icc 0 T := fun _ w => w.2.2.1.2.2
  have f := (measure_mono (μ:=volume) sub).trans_lt isCompact_Icc.measure_lt_top
  refine le_trans ?_ (measureReal_mono t f.ne)
  rw [Real.volume_real_Icc]
  exact h.trans (le_max_left ..)

lemma speed (P : Density T) (D : ℝ) :
    ∃ R, 0 < R ∧ ∀ H : Force T, H.cost ≤ 1 → ∀ K ⊆ closedBall (0:PhasePoint) D, Speed P H K R := by
  obtain ⟨R,l,h⟩ := Returns.Chart.reference_range P D
  have gp := growth_pos P
  refine ⟨R+growth P,add_pos l gp,?_⟩
  intro H k K sub z m y t ht
  have a := h t ht _ (mem_closedBall_zero_iff.mp (sub m))
  have b := h t ht _ (mem_closedBall_zero_iff.mp (sub y))
  have u := H.stability P (left_mem_Icc.mpr (ht.1.trans ht.2)) ht z.1
  rw [dist_eq_norm] at u
  have w := u.trans (mul_le_of_le_one_left gp.le k)
  rw [Force.zero_go]
  exact ⟨(norm_snd_le _).trans_lt ((norm_le_norm_sub_add _ (P.move 0 t z.1)).trans_lt
    (by rw [add_comm];exact add_lt_add_of_lt_of_le a w)),b.trans (lt_add_of_pos_right _ gp)⟩

end
end CoulombR12.DatedForce
