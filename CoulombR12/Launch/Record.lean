import CoulombR12.Launch.Weighted
import CoulombR12.Returns.Visits

/-! First launch as an integration variable with the parent kept fixed.
The coordinates are a displacement, a date, and an absolute velocity.
The incoming speed restriction can be retained independently. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace LaunchTest
open Returns Exceptional
variable {T R s t u a d p q r A c η δ L C D b : ℝ} {P : Density T} {K K' : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {Z X Y : Curve} {n m : ℕ} {z : PhasePoint}
attribute [local irreducible] Density.move

variable {Q : ℝ} {U : Set PhasePoint} {E : Set Launch}

def coordinates (P : Density T) (X : Curve) (y : PhasePoint × ℝ) : R3 × Launch :=
  ((P.move 0 y.2 y.1).1-X y.2,y.2,(P.move 0 y.2 y.1).2)

theorem unit_volume (P : Density T) (X : Curve) :
    MeasurePreserving (coordinates P X) volume volume := by
  let : (volume : Measure PhasePoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  let f := fun t z => P.move 0 t z - (X t,(0:R3))
  have m : Measurable (uncurry f) :=
    ((P.move_cont (continuous_const (y:=0)) continuous_fst continuous_snd).sub
      ((X.continuous.comp continuous_fst).prodMk continuous_const)).measurable
  have h : MeasurePreserving (fun p : ℝ × PhasePoint => (p.1,f p.1 p.2)) volume volume := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g:=f) m
      (Eventually.of_forall fun t => ?_)
    have j : MeasurePreserving (P.move 0 t) volume volume := by
      simpa only [Force.zero_go] using Chart.go_preserves P 0 t
    simpa only [f,sub_eq_add_neg,Function.comp_def] using
      ((measurePreserving_add_right (volume : Measure PhasePoint) (-((X t,0):PhasePoint))).comp j).map_eq
  have a := (Chart.switch ℝ R3 R3).comp (h.comp
    (Measure.measurePreserving_swap (μ:=(volume:Measure PhasePoint)) (ν:=(volume:Measure ℝ))))
  have e : coordinates P X = (fun a : ℝ × R3 × R3 => (a.2.1,a.1,a.2.2)) ∘
      (fun p : ℝ × PhasePoint => (p.1,f p.1 p.2)) ∘ Prod.swap := by
    ext x <;> simp [coordinates,f]
  rw [e]
  exact a

def register (P : Density T) (X : Curve) (p : ℝ) (E : Set Launch) :=
  coordinates P X ⁻¹' (closedBall 0 (2*p) ×ˢ E)

theorem registered (P : Density T) (X : Curve) (pp : 0 < p) (m : MeasurableSet E)
    (f : volume E ≠ ⊤) :
    MeasurableSet (register P X p E) ∧ volume (register P X p E) ≠ ⊤ ∧
      volume.real (register P X p E) = (2*p)^3*unitBallVolumeR3 * volume.real E := by
  have v := unit_volume P X
  have k : MeasurableSet (closedBall (0:R3) (2*p) ×ˢ E) := measurableSet_closedBall.prod m
  refine ⟨k.preimage v.measurable,?_,?_⟩
  · rw [register,v.measure_preimage k.nullMeasurableSet,Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne f
  rw [register,v.measureReal_preimage k.nullMeasurableSet,Measure.volume_eq_prod,
    measureReal_prod_prod,volume_real_closedBall_R3 _ (by positivity : 0 ≤ 2*p)]

def hit (P : Density T) (X : Curve) (d p Q : ℝ) (E : Set Launch) :=
  {z : PhasePoint | ∃ s ∈ Icc 0 T, ∃ t ∈ Icc 0 T, d ≤ |t-s| ∧
    ∀ a ∈ Icc 0 T, d/2 ≤ |a-t| → Q*|a-s| ≤ p →
    dist (P.move 0 a z).1 (X a) ≤ 2*p ∧ (a,(P.move 0 a z).2) ∈ E}

theorem duration_le (dp : 0 < d) (pp : 0 < p) (qp : 0 < Q) (bp : 0 < D)
    (e : p ≤ D*Q) (m : MeasurableSet E) (f : volume E ≠ ⊤)
    (time : ∀ e ∈ E, e.1 ∈ Icc 0 T) (h : U ⊆ hit P X d p Q E) :
    volume U ≠ ⊤ ∧
    min (d/(4*D)) 1 * volume.real U ≤ 8*unitBallVolumeR3*p^2*Q*volume.real E := by
  obtain ⟨w,j,b⟩ := Chart.persistence_window qp pp e dp bp
  obtain ⟨g,i,y⟩ := registered P X pp m f
  have step : ∀ z ∈ U,
      min (d/(4*D)) 1 * p/Q ≤ fibre volume (register P X p E) z := by
    intro z hz
    obtain ⟨s,hs,t,ht,lag,v⟩ := h hz
    obtain ⟨r,u,r₁,u₁,a₁,a₂⟩ := inward_interval ht hs (by rwa [abs_sub_comm])
      (j.trans (by linarith : d/4 ≤ d/2))
    have sub : Icc r u ⊆ Prod.mk z ⁻¹' register P X p E := by
      intro a ha
      obtain ⟨x,x₂⟩ := v a (Icc_subset_Icc r₁ u₁ ha) (a₂ a ha).1
        ((mul_le_mul_of_nonneg_left (a₂ a ha).2 qp.le).trans b)
      exact ⟨mem_closedBall_zero_iff.mpr (by rw [dist_eq_norm] at x; exact x),x₂⟩
    have tfin : volume (Prod.mk z ⁻¹' register P X p E) ≠ ⊤ := by
      have bound : Prod.mk z ⁻¹' register P X p E ⊆ Icc 0 T :=
        fun a ha => time (a,(P.move 0 a z).2) ha.2
      exact ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono bound)
    refine le_trans ?_ (measureReal_mono sub tfin)
    rw [Real.volume_real_Icc]
    exact a₁.trans (le_max_left ..)
  obtain ⟨u,c⟩ := occupancy_cost (ν:=volume) (ν₀:=volume) g i w step
  rw [show (volume.prod volume : Measure (PhasePoint × ℝ)).real (register P X p E) =
      volume.real (register P X p E) from rfl,y] at c
  refine ⟨u,?_⟩
  apply le_of_mul_le_mul_right _ pp
  convert (mul_le_mul_of_nonneg_right c qp.le) using 1 <;> field_simp
  ring

end LaunchTest
end
end CoulombR12
