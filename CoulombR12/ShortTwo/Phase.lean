import CoulombR12.ShortTwo.Improved

/-! ATG DoubleMotion and DoublePhase on a general interval. The expansion requires only a local time gap. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ShortTwo
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles TreeVolume TwoChords Lag
open scoped Interval RealInnerProductSpace
variable {B : ExtendedBackground} {L : RoughSpatialField}
    {s t a b c p q r d g h w C R K T N M Q W : ℝ} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint} {f : ℝ → ℝ → PhasePoint → ℝ≥0∞}
    {p' q' t' : ℝ} {L₀ : ℝ≥0∞} {m σ τ ξ δ β γ : ℝ} {E : Set PhasePoint}
    {x₀ v₀ : R3} {A : FlowData a T}
variable (vol : Preserves B L) (localJ : Short L J)
open TwoChords.Residence (base thick thin Moves)
variable {μ : ℝ}

include vol

lemma two_time {t t' : ℝ}
    (ht : t ∈ Icc (-B.Tbar) B.T) (ht' : t' ∈ Icc (-B.Tbar) B.T) (hne : t ≠ t')
    (short : |t'-t| ≤ Local.localTime L.lip)
    {g : R3 × R3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : PhasePoint, g ((move B L t z).1,(move B L t' z).1) ≤
      ENNReal.ofReal ((15 / 14 : ℝ)^3 * (|t - t'|^3)⁻¹) *
        ∫⁻ x : R3, ∫⁻ y : R3, g (x,y) := by
  let F := fun z : PhasePoint =>
    (L.flow ht (g:=fun _ => 0) integrableOn_zero).atPhase z t'
  have hd : 0 < |t'-t| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hc : 0 < (14/15:ℝ)*|t'-t| := by positivity
  have comp (z : PhasePoint) : F (move B L t z) = move B L t' z := by
    unfold F
    rw [move_at ht,L.flow_restart (Kick.zero B) ht ht',←move_at ht']
  have hm : Measurable F := L.pulse_flow_measurable (g:=fun _ _ => 0) measurable_const
    (fun _ => integrableOn_zero) measurable_const measurable_const (fun _ => ht) (fun _ => ht')
    measurable_id
  have mg : Measurable (fun z => g (z.1,(F z).1)) :=
    hg.comp (measurable_fst.prodMk hm.fst)
  simp_rw [←comp]
  rw [(vol t).lintegral_comp_emb (show MeasurableEmbedding (move B L t)
    from (vol t).measurable.measurableEmbedding (move_inj ..)) (fun z => g (z.1,(F z).1))]
  rw [Measure.volume_eq_prod, lintegral_prod _ mg.aemeasurable,
    ←lintegral_const_mul _ hg.lintegral_prod_right']
  apply lintegral_mono
  intro x
  have eq : (15/14:ℝ)^3 * (|t-t'|^3)⁻¹ = (((14/15:ℝ)*|t'-t|)⁻¹)^3 := by
    rw [abs_sub_comm t t'];field_simp
  rw [eq]
  exact lintegral_comp_le_of_expanding hc
    (hm.fst.comp (measurable_const.prodMk measurable_id))
    (fun v w => Local.flow_expansion L (g:=fun _ => 0) integrableOn_zero ht ht' short x v w)
    (hg.comp (measurable_const.prodMk measurable_id))

lemma WIntegrand_mass_le {t : ℝ} (_ht : t ∈ Icc (-B.Tbar) B.T)
    {C3 p q : ℝ} (hC3 : 0 < C3) (hp : 0 < p) (hq : 0 < q)
    (Xpos Xvel : ℝ → R3) :
    ∫⁻ z : PhasePoint,
        WIntegrand C3 p q Xpos Xvel (fun s => (move B L s z).1) (fun s => (move B L s z).2) t
           ≤
      ENNReal.ofReal (unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) := by
  let h : PhasePoint → ℝ≥0∞ := fun w =>
    if ‖Xpos t - w.1‖ ≤ C3 * p ∧ ‖Xvel t - w.2‖ ≤ C3 * q then
      ENNReal.ofReal ((p ^ 3 * q)⁻¹)
    else 0
  have hh_meas : Measurable h := by
    have hset : MeasurableSet {w : PhasePoint | ‖Xpos t - w.1‖ ≤ C3 * p ∧ ‖Xvel t - w.2‖ ≤ C3 * q} :=
      (measurableSet_le (measurable_const.sub measurable_fst).norm measurable_const).inter
        (measurableSet_le (measurable_const.sub measurable_snd).norm measurable_const)
    exact measurable_const.ite hset measurable_const
  change ∫⁻ z : PhasePoint, h (move B L t z)  ≤ _
  rw [(vol t).lintegral_comp hh_meas]
  have hprod : ∫⁻ w : PhasePoint, h w =
      ENNReal.ofReal ((p ^ 3 * q)⁻¹) *
        (volume (Metric.closedBall (Xpos t) (C3 * p)) *
          volume (Metric.closedBall (Xvel t) (C3 * q))) := by
    let S : Set PhasePoint :=
      Metric.closedBall (Xpos t) (C3 * p) ×ˢ Metric.closedBall (Xvel t) (C3 * q)
    have hS_meas : MeasurableSet S := measurableSet_closedBall.prod measurableSet_closedBall
    have heq : h = S.indicator (fun _ => ENNReal.ofReal ((p ^ 3 * q)⁻¹)) := by
      ext w
      by_cases hw : w ∈ S
      · have h1 : ‖Xpos t - w.1‖ ≤ C3 * p := by
          rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hw.1
        have h2 : ‖Xvel t - w.2‖ ≤ C3 * q := by
          rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hw.2
        simp [h, Set.indicator_of_mem hw, h1, h2]
      · have hnot : ¬ (‖Xpos t - w.1‖ ≤ C3 * p ∧ ‖Xvel t - w.2‖ ≤ C3 * q) := by
          intro ⟨h1, h2⟩
          apply hw
          exact ⟨by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h1,
                 by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h2⟩
        simp [h, Set.indicator_of_notMem hw, hnot]
    rw [heq, lintegral_indicator hS_meas, setLIntegral_const,
      Measure.volume_eq_prod, Measure.prod_prod]
  rw [hprod, volume_closedBall_R3 (Xpos t) (by positivity), volume_closedBall_R3 (Xvel t) (by positivity)]
  rw [← ENNReal.ofReal_mul (by have := unitBallVolumeR3_pos; positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq; congr 1
  field_simp [ne_of_gt hp, ne_of_gt hq]

/-- Two-time density bound for `H_t` against any measurable `h : R3 → ℝ≥0∞` evaluated at `Y(t')`. -/
lemma WIntegrand_two_time_le {t t' : ℝ}
    (ht : t ∈ Icc (-B.Tbar) B.T) (ht' : t' ∈ Icc (-B.Tbar) B.T) (hne : t ≠ t')
    (short : |t'-t| ≤ Local.localTime L.lip)
    {C3 p q : ℝ} (hC3 : 0 < C3) (hp : 0 < p) (hq : 0 < q)
    (Xpos Xvel : ℝ → R3) {h : R3 → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z : PhasePoint,
        WIntegrand C3 p q Xpos Xvel (fun s => (move B L s z).1) (fun s => (move B L s z).2) t *
          h (move B L t' z).1  ≤
      ENNReal.ofReal ((15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 / (q * |t - t'| ^ 3)) *
        ∫⁻ y : R3, h y := by
  let g : R3 × R3 → ℝ≥0∞ := fun xy =>
    (if ‖Xpos t - xy.1‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) * h xy.2
  have hg_meas : Measurable g := by
    have h1 : Measurable (fun xy : R3 × R3 =>
        if ‖Xpos t - xy.1‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) :=
      measurable_const.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
    exact h1.mul (hh.comp measurable_snd)
  have hle : ∫⁻ z : PhasePoint,
      WIntegrand C3 p q Xpos Xvel (fun s => (move B L s z).1) (fun s => (move B L s z).2) t *
        h (move B L t' z).1  ≤
      ∫⁻ z : PhasePoint, g ((move B L t z).1, (move B L t' z).1)  := by
    refine lintegral_mono fun z => ?_
    dsimp only [g, WIntegrand]
    gcongr
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 h1.1)
    · exact zero_le
    · exact le_rfl
  refine hle.trans ((ShortTwo.two_time vol ht ht' hne short hg_meas).trans ?_)
  have hint_g : ∫⁻ x : R3, ∫⁻ y : R3, g (x, y) =
      ENNReal.ofReal (unitBallVolumeR3 * C3 ^ 3 / q) * ∫⁻ y : R3, h y := by
    have h1 : ∀ x : R3, ∫⁻ y : R3, g (x, y) =
        (if ‖Xpos t - x‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) * ∫⁻ y : R3, h y :=
      fun x => by
        dsimp only [g]
        exact lintegral_const_mul' (if ‖Xpos t - x‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) h
          (by split_ifs <;> simp)
    simp_rw [h1]
    have hball : ∀ x : R3,
        (if ‖Xpos t - x‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) * (∫⁻ y : R3, h y) =
        (Metric.closedBall (Xpos t) (C3 * p)).indicator
          (fun _ => ENNReal.ofReal ((p ^ 3 * q)⁻¹) * ∫⁻ y : R3, h y) x := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (Xpos t) (C3 * p)
      · have : ‖Xpos t - x‖ ≤ C3 * p := by
          rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hx
        simp [Set.indicator_of_mem hx, this]
      · have : ¬ ‖Xpos t - x‖ ≤ C3 * p := by
          intro h1; apply hx; rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h1
        simp [Set.indicator_of_notMem hx, this]
    simp_rw [hball]
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const,
      volume_closedBall_R3 (Xpos t) (by positivity), mul_right_comm,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp [ne_of_gt hp, ne_of_gt hq]
  rw [hint_g, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq; congr 2
  have hd_pos : 0 < |t - t'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  field_simp [ne_of_gt hq, ne_of_gt hd_pos]

end
end CoulombR12.ShortTwo
