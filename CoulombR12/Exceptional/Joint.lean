import CoulombR12.Exceptional.TimePairs

/-! The upper estimate for visits to two spatial sections of a measurable
set at separated times. No velocity support bound is used. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

open Local (localTime)
abbrev SpaceTime := ℝ × R3

def area (T : ℝ) : Measure SpaceTime := (times T).prod volume
def dates (T : ℝ) : Measure Dates := (times T).prod (times T)
instance dates_finite : IsFiniteMeasure (dates T) := by unfold dates; infer_instance

variable (P : Density T)
def atTwo (s t : ℝ) (z : PhasePoint) := ((P.move 0 s z).1,(P.move 0 t z).1)

theorem atTwo_meas (s t : ℝ) : Measurable (atTwo P s t) :=
  ((P.move_cont continuous_const continuous_const continuous_id).fst.prodMk
    (P.move_cont continuous_const continuous_const continuous_id).fst).measurable

theorem positions (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (dp : 0 < δ) (lo : δ ≤ |t-s|) (hi : |t-s| ≤ localTime P.M)
    {A B : Set R3} (m : MeasurableSet A) (n : MeasurableSet B) :
    volume (atTwo P s t ⁻¹' (A ×ˢ B)) ≤ ENNReal.ofReal (((14/15:ℝ)*δ)⁻¹ ^ 3) *
      (volume A * volume B) := by
  let g := (A ×ˢ B).indicator (1 : R3 × R3 → ℝ≥0∞)
  have mg : Measurable g := measurable_one.indicator (m.prod n)
  have m₀ := left_mem_Icc.mpr (hs.1.trans hs.2)
  have ne : t ≠ s := sub_ne_zero.mp (abs_pos.mp (dp.trans_le lo))
  have z := Local.two_time_lintegral_le P m₀ hs ht ne hi (force:=fun _ => 0) integrableOn_zero
    (μ:=volume) (C:=1) (by simp) zero_le_one mg
  have a : (∫⁻ z, g (atTwo P s t z)) ≤ ENNReal.ofReal (((14/15:ℝ)*|t-s|)⁻¹ ^ 3) *
      (∫⁻ x, ∫⁻ y, g (x,y)) := by
    simp only [atTwo,P.move_eq m₀ hs,P.move_eq m₀ ht,one_mul] at z ⊢
    exact z
  rw [← lintegral_prod g mg.aemeasurable] at a
  have h : ∫⁻ z, g (atTwo P s t z) = volume (atTwo P s t ⁻¹' (A ×ˢ B)) := by
    rw [← lintegral_indicator_one ((m.prod n).preimage (atTwo_meas P s t))]
    exact lintegral_congr fun z => (indicator_comp_right (g:=(1 : R3 × R3 → ℝ≥0∞))
      (s:=A ×ˢ B) (x:=z) (atTwo P s t)).symm
  unfold g at a h
  rw [h,lintegral_indicator_one (m.prod n),Measure.prod_prod] at a
  exact a.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_left lo (by norm_num))) 3)) _)

def track (H : Set SpaceTime) (z : PhasePoint) := {s | (s,(P.move 0 s z).1) ∈ H}
def timed (H : Set SpaceTime) := {e : PhasePoint × ℝ | e.2 ∈ track P H e.1}
def dwell (H : Set SpaceTime) (r : ℝ) :=
  {z | r ≤ (times T).real (track P H z)}
def twice (H : Set SpaceTime) (δ : ℝ) :=
  {e : PhasePoint × Dates | e.2 ∈ separated (track P H e.1) δ (localTime P.M)}

variable {H : Set SpaceTime}
lemma timed_meas (m : MeasurableSet H) : MeasurableSet (timed P H) :=
  m.preimage (continuous_snd.prodMk
    (P.move_cont continuous_const continuous_snd continuous_fst).fst).measurable

lemma track_meas (m : MeasurableSet H) (z : PhasePoint) : MeasurableSet (track P H z) :=
  (timed_meas P m).preimage (measurable_const.prodMk measurable_id)

lemma dwell_meas (m : MeasurableSet H) (r : ℝ) : MeasurableSet (dwell P H r) :=
  measurableSet_le measurable_const (fibre_meas (times T) (timed_meas P m))

lemma twice_meas (m : MeasurableSet H) (δ : ℝ) : MeasurableSet (twice P H δ) :=
  (((timed_meas P m).preimage (measurable_fst.prodMk measurable_snd.fst)).inter
    ((timed_meas P m).preimage (measurable_fst.prodMk measurable_snd.snd))).inter
    (measurableSet_Icc.preimage (measurable_snd.snd.sub measurable_snd.fst).abs)

lemma dates_ae (T : ℝ) : ∀ᵐ e ∂dates T, e ∈ Icc 0 T ×ˢ Icc 0 T := by
  rw [dates,times,Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

theorem twice_upper (m : MeasurableSet H) (dp : 0 < δ) :
    (volume.prod (dates T)) (twice P H δ) ≤
      ENNReal.ofReal (((14/15:ℝ)*δ)⁻¹ ^ 3) * ((area T) H)^2 := by
  let f (t : ℝ) := (volume : Measure R3) (Prod.mk t ⁻¹' H)
  have fm : Measurable f := measurable_measure_prodMk_left m
  have m₂ : Measurable (fun e : Dates => f e.1*f e.2) :=
    (fm.comp measurable_fst).mul (fm.comp measurable_snd)
  let C := ENNReal.ofReal (((14/15:ℝ)*δ)⁻¹ ^ 3)
  have a : (∫⁻ e, C*(f e.1*f e.2) ∂dates T) = C*((area T) H)^2 := by
    rw [lintegral_const_mul _ m₂,
      dates,lintegral_prod _ m₂.aemeasurable]
    simp_rw [lintegral_const_mul _ fm]
    rw [lintegral_mul_const _ fm,area,Measure.prod_apply m,sq]
  refine le_trans ?_ a.le
  rw [Measure.prod_apply_symm (twice_meas P m δ)]
  apply lintegral_mono_ae
  filter_upwards [dates_ae T] with e he
  by_cases h : |e.2-e.1| ∈ Icc δ (localTime P.M)
  · refine le_trans (measure_mono ?_) (positions P he.1 he.2 dp h.1 h.2
      (m.preimage (measurable_const.prodMk measurable_id))
      (m.preimage (measurable_const.prodMk measurable_id)))
    exact fun _ x => x.1
  have b : (fun z => (z,e)) ⁻¹' twice P H δ = ∅ :=
    eq_empty_of_forall_notMem (fun _ g => h g.2)
  rw [b,measure_empty]
  exact bot_le

end Exceptional
end
end CoulombR12
