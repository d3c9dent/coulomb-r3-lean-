import CoulombR12.Classical.WindowFlow
import CoulombR3.Section4.MainTheorem

/-! Positive time data for the normalized R12 interval. There is no smallness
requirement on the time integral of the field derivative. The auxiliary
negative-time interval carries the same free shear as in ATG. -/

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000

structure IntervalBackground extends VlasovBackground where
  Tbar : ℝ
  hTbar : 0 < Tbar
  hTbar_le : Tbar ≤ T
  D0 : ℝ → ℝ
  hD0_nn : ∀ t, 0 ≤ D0 t
  hD0_zero : ∀ t < 0, D0 t = 0
  hD0_int : IntegrableOn D0 (Icc (0 : ℝ) T) volume
  hE_lip_D0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : R3, ‖E t x - E t y‖ ≤ D0 t * ‖x - y‖
  /-- Two-time characteristic flow `Ψ t t' w` transporting phase point `w` from time `t` to `t'`. -/
  Ψ : ℝ → ℝ → PhasePoint → PhasePoint
  hΨ_meas : ∀ t t', Measurable (Ψ t t')
  hΨ0_joint_meas : Measurable (fun p : ℝ × PhasePoint => Ψ 0 p.1 p.2)
  hΨ_self : ∀ t w, Ψ t t w = w
  hΨ_zero : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, Ψ 0 t z = Φ t z
  hΨ_comp : ∀ t ∈ Icc (-Tbar) T, ∀ t' ∈ Icc (-Tbar) T, ∀ z,
    Ψ t t' (Ψ 0 t z) = Ψ 0 t' z
  hΨ_cont_pos : ∀ t ∈ Icc (-Tbar) T, ∀ w, ContinuousOn (fun s => (Ψ t s w).1) (Icc (-Tbar) T)
  hΨ_cont_vel : ∀ t ∈ Icc (-Tbar) T, ∀ w, ContinuousOn (fun s => (Ψ t s w).2) (Icc (-Tbar) T)
  hΨ_ode_pos : ∀ t ∈ Icc (-Tbar) T, ∀ s ∈ Icc (-Tbar) T, ∀ w,
    (Ψ t s w).1 - w.1 = ∫ u in t..s, (Ψ t u w).2
  hΨ_ode_vel : ∀ t ∈ Icc (-Tbar) T, ∀ s ∈ Icc (-Tbar) T, ∀ w,
    (Ψ t s w).2 - w.2 = ∫ u in t..s, (if u < 0 then (0 : R3) else E u (Ψ t u w).1)
  /-- Extended phase density `f_ext t` (equals `f t` on `[0, T]` and free-streamed `f 0` on `[-Tbar, 0)`). -/
  fExt : ℝ → PhasePoint → ℝ
  hfExt_meas : ∀ t, Measurable (fExt t)
  hfExt_nn : ∀ t ∈ Icc (-Tbar) T, ∀ w, 0 ≤ fExt t w
  hfExt_bound : ∀ t ∈ Icc (-Tbar) T, ∀ w, fExt t w ≤ Cf
  hfExt_support : ∀ t ∈ Icc (-Tbar) T, ∀ w, fExt t w ≠ 0 → ‖w.1‖ + ‖w.2‖ ≤ C0 + C0 + Emax
  hΨ_transport : ∀ t ∈ Icc (-Tbar) T,
    Measure.map (Ψ 0 t) (phaseDensity (f 0)) = phaseDensity (fExt t)

/-- Normalized interval. The number a only sets the extent of the free shear. -/
structure FlowData (a T : ℝ) extends Density T where
  ha : 0 < a
  haT : a ≤ T
  hT : T ≤ 1

namespace FlowData
variable {a T : ℝ} (S : FlowData a T)
def E := selfField S.f
def field := Window.canonical S.toDensity
def C := S.toDensity.M
theorem pos : 0 ≤ S.C := le_max_left ..
theorem poisson (t : ℝ) (ht : t ∈ Icc 0 T) (x : R3) :
    Integrable (fun z : PhasePoint => S.f t z • coulombK (x - z.1)) volume ∧
    S.E t x = ∫ z, S.f t z • coulombK (x - z.1) := ⟨S.poisson_int ht x,rfl⟩
include S in
theorem origin : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,S.ha.le.trans S.haT⟩
def U := S.field.flow S.origin (integrableOn_zero (μ := volume) (s := Icc (0:ℝ) T) )
def Φ (t : ℝ) (z : PhasePoint) := S.U.atPhase z (max 0 (min T t))

theorem eval {t : ℝ} (ht : t ∈ Icc 0 T) (z : PhasePoint) : S.Φ t z = S.U.atPhase z t := by
  rw [Φ,min_eq_right ht.2,max_eq_right ht.1]

set_option maxHeartbeats 2000000 in
theorem joint : Continuous (fun p : ℝ × PhasePoint => S.Φ p.1 p.2) := by
  let clamp (t : ℝ) : Icc 0 T := ⟨max 0 (min T t),le_max_left ..,max_le S.origin.2 (min_le_left ..)⟩
  have hc : Continuous clamp := (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let arg (p : ℝ × PhasePoint) : Icc 0 T × PhasePoint × Icc 0 T :=
    (⟨0,S.origin⟩,p.2,clamp p.1)
  have hc' : Continuous arg := continuous_const.prodMk
    (continuous_snd.prodMk (hc.comp continuous_fst))
  let f (p : Icc 0 T × PhasePoint × Icc 0 T) :=
    S.field.transport (g := fun _ => 0) (integrableOn_zero) p.1 p.2.1 p.2.2
  have hf : Continuous f := S.field.continuous_transport (g := fun _ => 0) integrableOn_zero
  have he : (fun p : ℝ × PhasePoint => S.Φ p.1 p.2) = f ∘ arg := by
    funext p
    unfold Φ U f arg RoughSpatialField.transport clamp
    rfl
  rw [he]
  exact hf.comp hc'

theorem preserves {t : ℝ} (ht : t ∈ Icc 0 T) :
    MeasurePreserving (S.Φ t) volume volume := by
  rw [show S.Φ t = fun z => S.U.atPhase z t from funext (S.eval ht)]
  apply S.field.flow_measurePreserving S.origin ht
  intro r hr x u v
  simpa [field,Window.canonical,RoughFieldData.extend,E,hr] using S.sym r hr x u v

theorem eqn (z : PhasePoint) {t : ℝ} (ht : t ∈ Icc 0 T) :
    S.Φ t z = z + ∫ r in (0:ℝ)..t, ((S.Φ r z).2,S.E r (S.Φ r z).1) := by
  rw [S.eval ht,S.U.equation z t ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  have h := uIcc_subset_Icc S.origin ht hr
  simp [S.eval h,RoughSpatialField.phase,field,Window.canonical,RoughFieldData.extend,E,h]

theorem curve (z : PhasePoint) : Continuous (fun t => S.Φ t z) :=
  S.joint.comp (continuous_id.prodMk continuous_const)

theorem tangent (z : PhasePoint) :
    ContinuousOn (fun r => ((S.Φ r z).2,S.E r (S.Φ r z).1)) (Icc 0 T) := by
  have hm : MapsTo (fun r => (r,(S.Φ r z).1)) (Icc 0 T) (Icc 0 T ×ˢ (univ : Set R3)) :=
    fun _ ht => ⟨ht,trivial⟩
  have he := S.ce.comp (continuousOn_id.prodMk (S.curve z).fst.continuousOn) hm
  exact (S.curve z).snd.continuousOn.prodMk he

theorem velocity (z : PhasePoint) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => S.Φ r z) ((S.Φ t z).2,S.E t (S.Φ t z).1) t := by
  have hJ : Icc 0 T ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp (by rwa [interior_Icc])
  have hc := S.tangent z
  have hi := hc.integrableOn_Icc (μ := volume)
  have hm := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hi.aestronglyMeasurable hJ
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hi.mono_set (uIcc_subset_Icc S.origin (Ioo_subset_Icc_self ht))).intervalIntegrable hm
    (hc.continuousAt hJ)).const_add z
  exact hd.congr_of_eventuallyEq (by filter_upwards [hJ] with u hu using S.eqn z hu)

theorem conserved (z : PhasePoint) {t : ℝ} (ht : t ∈ Icc 0 T) :
    S.f t (S.Φ t z) = S.f 0 z := by
  have h0 : S.Φ 0 z = z := (S.eval S.origin z).trans (S.U.initial S.origin z)
  rcases ht.1.eq_or_lt with he|h
  · rw [← he,h0]
  let g (r : ℝ) := S.f r (S.Φ r z)
  have hc : ContinuousOn g (Icc 0 t) :=
    S.fc.comp (continuousOn_id.prodMk (S.curve z).continuousOn)
      (fun _ hr => ⟨Icc_subset_Icc_right ht.2 hr,trivial⟩)
  have hd (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt g 0 r := by
    have hu : r ∈ Ioo 0 T := ⟨hr.1,hr.2.trans_le ht.2⟩
    have hder := (hasDerivAt_id' r).prodMk (S.velocity z hu)
    rw [← S.vlasov r hu (S.Φ r z)]
    exact (S.derivative r hu _).comp_hasDerivAt r hder
  obtain ⟨u,_,he⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) h hc hd
  have heq := sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr h).ne')
  unfold g at heq
  rwa [h0] at heq

theorem measurable_f {t : ℝ} (ht : t ∈ Icc 0 T) : Measurable (S.f t) :=
  (show Continuous (S.f t) from continuous_iff_continuousAt.mpr
    (fun z => (S.phaseDeriv t ht z).continuousAt)).measurable

theorem transport {t : ℝ} (ht : t ∈ Icc 0 T) :
    Measure.map (S.Φ t) (phaseDensity (S.f 0)) = phaseDensity (S.f t) := by
  have hp := S.preserves ht
  ext E hE
  rw [Measure.map_apply hp.measurable hE,phaseDensity,phaseDensity,
    withDensity_apply _ (hp.measurable hE),withDensity_apply _ hE,
    ← lintegral_indicator (hp.measurable hE),← lintegral_indicator hE]
  let F := E.indicator fun z => ENNReal.ofReal (S.f t z)
  have hm : Measurable F := (S.measurable_f ht).ennreal_ofReal.indicator hE
  have he : ∫⁻ x, F (S.Φ t x) = ∫⁻ x, F x := by rw [← lintegral_map hm hp.measurable,hp.map_eq]
  refine Eq.trans ?_ he
  apply lintegral_congr
  intro z
  simp only [F,indicator,S.conserved z ht]; rfl
def clippedDensity (t : ℝ) := if t ∈ Icc 0 T then S.f t else 0

theorem f_eq {t : ℝ} (ht : t ∈ Icc 0 T) : S.clippedDensity t = S.f t := by simp [clippedDensity,ht]

theorem e_eq {t : ℝ} (ht : t ∈ Icc 0 T) (x : R3) : S.field.value t x = S.E t x := by
  simp [field,Window.canonical,RoughFieldData.extend,E,ht]

theorem ode_pos {t : ℝ} (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    (S.Φ t z).1 - z.1 = ∫ r in (0:ℝ)..t, (S.Φ r z).2 := by
  have hi := (((S.tangent z).integrableOn_Icc (μ := volume)).mono_set (uIcc_subset_Icc S.origin ht)).intervalIntegrable
  have he := congrArg (ContinuousLinearMap.fst ℝ R3 R3) (S.eqn z ht)
  rw [map_add,← ContinuousLinearMap.intervalIntegral_comp_comm _ hi,add_comm] at he
  exact sub_eq_iff_eq_add.mpr he

theorem ode_vel {t : ℝ} (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    (S.Φ t z).2 - z.2 = ∫ r in (0:ℝ)..t, S.field.value r (S.Φ r z).1 := by
  have hi := (((S.tangent z).integrableOn_Icc (μ := volume)).mono_set (uIcc_subset_Icc S.origin ht)).intervalIntegrable
  have he := congrArg (ContinuousLinearMap.snd ℝ R3 R3) (S.eqn z ht)
  rw [map_add,← ContinuousLinearMap.intervalIntegral_comp_comm _ hi,add_comm] at he
  refine (sub_eq_iff_eq_add.mpr he).trans (intervalIntegral.integral_congr ?_)
  exact fun r hr => (S.e_eq (uIcc_subset_Icc S.origin ht hr) _).symm

def base : VlasovBackground where
  T := T
  hT := S.ha.trans_le S.haT
  hT_le_one := S.hT
  L0 := S.C
  hL0 := S.pos
  C0 := S.c₀
  hC0 := S.hc₀
  Emax := S.C
  hEmax := S.pos
  E := S.field.value
  f := S.clippedDensity
  Cf := S.cf
  hCf := S.hcf
  hE_cont := S.ce.congr (fun p hp => S.e_eq hp.1 p.2)
  hE_bound _ _ := S.field.value_bound _
  hE_lip _ _ := S.field.value_lipschitz _
  hE_bound_global := S.field.value_bound
  hE_lip_global := S.field.value_lipschitz
  hE_self t ht x := by rw [S.f_eq ht,S.e_eq ht]; exact S.poisson t ht x
  hf_meas t := by
    unfold clippedDensity
    split
    · exact S.measurable_f (by assumption)
    · exact measurable_const
  hf_nonneg t ht := by rw [S.f_eq ht]; exact S.nonneg t ht
  hf_bound t ht := by rw [S.f_eq ht]; exact S.bounded t ht
  hf_lip t ht x y := by
    rw [S.f_eq ht,← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (S.phaseDeriv t ht z).hasFDerivWithinAt) (fun z _ => S.derivBound t ht z)
      convex_univ (mem_univ y) (mem_univ x)
  hf_support t ht := by rw [S.f_eq ht]; exact S.support t ht
  hf_prob t ht := by
    rw [S.f_eq ht,← S.transport ht]
    exact (Measure.isProbabilityMeasure_map_iff (S.preserves ht).measurable.aemeasurable).mpr S.prob
  Φ := S.Φ
  hΦ_meas t := (S.joint.comp (continuous_const.prodMk continuous_id)).measurable
  hΦ_joint := S.joint.measurable
  hΦ_ode_pos _ ht := S.ode_pos ht
  hΦ_ode_vel _ ht := S.ode_vel ht
  hΦ_cont_pos z := (S.curve z).fst.continuousOn
  hΦ_cont_vel z := (S.curve z).snd.continuousOn
  hΦ_transport t ht := by rw [S.f_eq ht,S.f_eq S.origin]; exact S.transport ht

def extended : IntervalBackground where
  toVlasovBackground := S.base
  Tbar := a
  hTbar := S.ha
  hTbar_le := S.haT
  D0 := (Icc 0 T).indicator S.D₀
  hD0_nn t := by
    by_cases h : t ∈ Icc 0 T
    · simpa [h] using Window.gradient_nn S.toDensity h
    · simp [h]
  hD0_zero t h := indicator_of_notMem (fun ht : t ∈ Icc 0 T => not_lt.mpr ht.1 h) _
  hD0_int := (Window.gradient_integrable S.toDensity S.origin.2).congr_fun
    (fun t ht => (indicator_of_mem ht S.D₀).symm) measurableSet_Icc
  hE_lip_D0 t ht x y := by
    change ‖S.field.value t x - S.field.value t y‖ ≤ (Icc 0 T).indicator S.D₀ t * _
    change t ∈ Icc 0 T at ht
    rw [indicator_of_mem ht,S.e_eq ht,S.e_eq ht]
    exact Picard.Jet.mean (S.de t ht) (S.bd t ht) x y
  Ψ := psi S.base S.ha.le
  hΨ_meas := psi_meas S.base S.ha.le
  hΨ0_joint_meas := Background.joint S.base S.ha.le
  hΨ_self t z := by
    by_cases h : t ∈ Icc (-a) S.base.T
    · rw [psi_eq S.base S.ha.le h h]; exact (flow S.base S.ha.le h).initial h z
    · simp [psi,h]
  hΨ_zero _ ht := forward S.base S.ha.le ht
  hΨ_comp _ ht _ hu := restart S.base S.ha.le ht hu
  hΨ_cont_pos _ ht z := ((flow S.base S.ha.le ht).continuousOn z).fst.congr
    (fun _ hu => congrArg Prod.fst (psi_eq S.base S.ha.le ht hu z))
  hΨ_cont_vel _ ht z := ((flow S.base S.ha.le ht).continuousOn z).snd.congr
    (fun _ hu => congrArg Prod.snd (psi_eq S.base S.ha.le ht hu z))
  hΨ_ode_pos _ ht _ hu z := (ode S.base S.ha.le ht hu z).1
  hΨ_ode_vel _ ht _ hu z := (ode S.base S.ha.le ht hu z).2
  fExt := density S.base
  hfExt_meas t := by
    by_cases h : t < 0
    · exact (show density S.base t = (S.base.f 0 ∘ shear (-t)) by funext z; simp [density,h]) ▸
        ((S.base.hf_meas 0).comp (shear_cont (-t)).measurable)
    · rw [show density S.base t = S.base.f t by funext z; simp [density,h] ]; exact S.base.hf_meas t
  hfExt_nn t ht z := by
    unfold density
    split
    · exact S.base.hf_nonneg 0 ⟨le_rfl,S.base.hT.le⟩ _
    · rename_i h; exact S.base.hf_nonneg t ⟨le_of_not_gt h,ht.2⟩ _
  hfExt_bound t ht z := by
    unfold density
    split
    · exact S.base.hf_bound 0 ⟨le_rfl,S.base.hT.le⟩ _
    · rename_i h; exact S.base.hf_bound t ⟨le_of_not_gt h,ht.2⟩ _
  hfExt_support _ ht := density_support S.base S.haT ht
  hΨ_transport _ ht := Background.transport S.base S.ha.le ht
end FlowData

end
end CoulombR12
