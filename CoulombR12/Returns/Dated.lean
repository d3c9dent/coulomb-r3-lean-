import CoulombR12.Returns.Chart

/-! Cost of a pair at two integrated dates, in the original phase coordinates.
The time used for changing coordinates is integrated as well. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Returns
variable {T R s t u a d p q r A c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

theorem occupancy_cost {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {ν₀ : Measure Y} [SFinite ν] [SFinite ν₀]
    {E : Set (X × Y)} {U : Set X} (m : MeasurableSet E) (b : (ν.prod ν₀) E ≠ ⊤)
    (hp : 0 < p) (a : ∀ x ∈ U, p ≤ fibre ν₀ E x) :
    ν U ≠ ⊤ ∧ p * ν.real U ≤ (ν.prod ν₀).real E := by
  obtain ⟨i,e⟩ := fibre_fubini m b
  have h := i.measure_ge_lt_top hp
  have sub : U ⊆ {x | p ≤ fibre ν₀ E x} := fun x hx => a x hx
  refine ⟨((measure_mono sub).trans_lt h).ne,?_⟩
  rw [e]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono sub h.ne) hp.le).trans
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg) i p)

namespace Chart
open CoulombR12.Units (domain domain_meas tests_domain)
variable {B D : ℝ} {n : ℕ}
attribute [local irreducible] Force.go

def front (v : Mark) : PhasePoint := (v.2.1.1.2+v.1,v.2.2.1)
def back (v : Mark) : PhasePoint := (v.2.1.1.2+0,v.2.2.2)

variable (P : Density T) (H G : Force T)

def fits (K : Set PhasePoint) (q : ℝ) := {v : Mark |
  dist (H.go P v.2.1.1.1 v.2.1.2 (front v)).1 (G.go P v.2.1.1.1 v.2.1.2 (back v)).1 ≤ q ∧
    H.go P v.2.1.1.1 0 (front v) ∈ K ∧ G.go P v.2.1.1.1 0 (back v) ∈ K}

theorem fits_meas (m : MeasurableSet K) (q : ℝ) : MeasurableSet (fits P H G K q) := by
  have a : Measurable front := by unfold front; fun_prop
  have b : Measurable back := by unfold back; fun_prop
  have c : Measurable (fun v : Mark => v.2.1.1.1) := measurable_snd.fst.fst.fst
  have e : Measurable (fun v : Mark => v.2.1.2) := measurable_snd.fst.snd
  have f : Measurable (fun _ : Mark => (0:ℝ)) := measurable_const
  exact (measurableSet_le ((meas_go P H c e a).fst.dist (meas_go P G c e b).fst)
    measurable_const).inter ((m.preimage (meas_go P H c f a)).inter
      (m.preimage (meas_go P G c f b)))

theorem fits_fibre (m : MeasurableSet K) (q : ℝ) {x : R3} (hx : ‖x‖ ≤ D) (hn : 0 ≤ D) :
    Prod.mk x ⁻¹' fits P H G K q = Overlap.common
      (flight P H (Offset.fixed x hx) m) (flight P G (Offset.zero hn) m) q := rfl

/-- A record of the two dates without an ordering restriction. -/
def record (K : Set PhasePoint) (R d p q : ℝ) :=
  initial P H G ⁻¹' (fits P H G K q ∩ (ball 0 p ×ˢ domain T R d))

theorem record_meas (m : MeasurableSet K) (R d p q : ℝ) :
    MeasurableSet (record P H G K R d p q) :=
  ((fits_meas P H G m q).inter (measurableSet_ball.prod (domain_meas ..))).preimage
    (initial_preserves P H G).measurable

theorem record_volume (m : MeasurableSet K) (R d p q : ℝ) :
    volume (record P H G K R d p q) =
      ((velocities p).prod (tests T R d)) (fits P H G K q) := by
  rw [record,(initial_preserves P H G).measure_preimage
      ((fits_meas P H G m q).inter (measurableSet_ball.prod (domain_meas ..))).nullMeasurableSet,
    tests_domain,velocities,Measure.prod_restrict,Measure.restrict_apply (fits_meas P H G m q)]
  rfl

theorem record_finite (m : MeasurableSet K) (R d p q : ℝ) :
    volume (record P H G K R d p q) ≠ ⊤ :=
  (record_volume P H G m R d p q).trans_ne (measure_ne_top _ _)

theorem record_cost (m : MeasurableSet K) (hp : 0 ≤ p) {C : ℝ}
    (a : ∀ x ∈ ball (0:R3) p, (tests T R d).real (Prod.mk x ⁻¹' fits P H G K q) ≤ C) :
    volume.real (record P H G K R d p q) ≤ p^3 * unitBallVolumeR3 * C := by
  have u := fibre_bound (μ:=velocities p) (ν:=tests T R d) (fits_meas P H G m q)
    ((ae_restrict_mem measurableSet_ball).mono a)
  rw [measureReal_def,record_volume P H G m]
  rw [show (velocities p).real univ = p^3 * unitBallVolumeR3 by
    rw [velocities,measureReal_restrict_apply MeasurableSet.univ,univ_inter,volume_real_ball_R3 _ hp] ] at u
  exact u

theorem one_extra_dates {P : Density T} (h : returnCondition W P) (S : Threshold W μ)
    (hR : 0 < R) (hd : 0 < d) (hD : 0 ≤ D) (he : 0 < η) (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Set PhasePoint) (_m : IsCompact K), Buffered S c n K →
      ∀ (H : Force T) (p q : ℝ), 0 ≤ p → p ≤ D → (n:ℝ)^(-B) ≤ q →
      volume.real (record P H 0 K R d p q) ≤
        p^3 * unitBallVolumeR3 * ((n:ℝ)^η * q^3 * (1+H.cost/q)^((3:ℝ)/2)) := by
  filter_upwards [one_extra h S hR hd hD he hB hc] with n g K m y H p q hp u l
  apply record_cost P H 0 m.measurableSet hp
  intro x hx
  have b := (mem_ball_zero_iff.mp hx).le.trans u
  rw [fits_fibre P H 0 m.measurableSet q b hD]
  exact g K m y H _ _ q l

end Chart

end Returns
end
end CoulombR12
