import CoulombR12.Fork.Pins

/-! An arbitrary hit test can be thickened in the full phase space and then integrated in reverse order. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {E : Set α}
    {Y : α → PhasePoint} {p : ℝ} {K c : ℝ≥0∞} {S : Set PhasePoint}

def size (p : ℝ) := (p^3*unitBallVolumeR3)^2

lemma size_pos (h : 0 < p) : 0 < size p := by
  have q := (measure_ball_pos volume (0:R3) h)
  rw [Fork.ball_eq _ h.le] at q
  have := ENNReal.ofReal_pos.mp q
  exact pow_pos this _

theorem phase_ball (z : PhasePoint) (pn : 0 ≤ p) :
    volume (Metric.ball z p) = ENNReal.ofReal (size p) := by
  have e : Metric.ball z p = Metric.ball z.1 p ×ˢ Metric.ball z.2 p := by
    ext x
    simp only [mem_prod,mem_ball,Prod.dist_eq,max_lt_iff]
  rw [e,Measure.volume_eq_prod,Measure.prod_prod,Fork.ball_eq _ pn,Fork.ball_eq _ pn,
    ← ENNReal.ofReal_mul (by have := unitBallVolumeR3_nonneg; positivity),size,pow_two]

theorem thicken (m : MeasurableSet E) (y : Measurable Y) (pp : 0 < p)
    (inner : ∀ z : PhasePoint, ∀ F : Set α, MeasurableSet F → F ⊆ E →
      (∀ a ∈ F, dist (Y a) z ≤ p) → μ F ≤ c)
    (outer : volume S ≤ K)
    (hit : ∀ a ∈ E, ∀ z : PhasePoint, dist (Y a) z ≤ p → z ∈ S) :
    μ E * ENNReal.ofReal (size p) ≤ c * K := by
  let H : Set (α × PhasePoint) := {a | a.1 ∈ E ∧ dist a.2 (Y a.1) < p}
  have hm : MeasurableSet H := (m.preimage measurable_fst).inter
    (measurableSet_lt (measurable_snd.dist (y.comp measurable_fst)) measurable_const)
  have b : μ E * ENNReal.ofReal (size p) ≤ (μ.prod volume) H := by
    rw [Measure.prod_apply hm,mul_comm,← setLIntegral_const]
    refine le_trans (setLIntegral_mono' m ?_) (setLIntegral_le_lintegral E _)
    intro a ha
    have i : Metric.ball (Y a) p ⊆ Prod.mk a ⁻¹' H := fun _ hx => ⟨ha,hx⟩
    rw [← phase_ball (Y a) pp.le]
    exact measure_mono i
  have d (z : PhasePoint) (_ : z ∈ toMeasurable volume S) :
      μ ((fun w => (w,z)) ⁻¹' H) ≤ c :=
    inner z _ (hm.preimage (measurable_id.prodMk measurable_const)) (fun _ h => h.1)
      (fun _ g => (dist_comm _ _).trans_le g.2.le)
  refine b.trans ((Fork.cols hm (measurableSet_toMeasurable volume S)
    (fun a h => subset_toMeasurable volume S (hit _ h.1 a.2 ((dist_comm _ _).trans_le h.2.le))) d).trans
    (mul_le_mul_right ?_ _))
  rwa [measure_toMeasurable]


end
end CoulombR12.Jump
