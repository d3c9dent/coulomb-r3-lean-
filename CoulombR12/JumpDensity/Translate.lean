import CoulombR12.JumpDensity.Law

/-! A velocity translation depending on the incoming label and domination of the joint phase measure. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpDensity
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Rotation (SO haar matrix)
open ScatteringLaw (act average profile axis axis_unit)
variable {r δ η s t C K a N : ℝ} {f : R3 → ℝ≥0∞} {j x : R3}
set_option synthInstance.maxSize 8192

lemma sharp (dp : 0 < δ) (hp : 0 < η) (big : δ^6 ≤ r) :
    (4*Real.pi*r^2*η)⁻¹ ≤ (4*Real.pi)⁻¹ * (δ^12)⁻¹ * η⁻¹ := by
  have l : δ^12 ≤ r^2 := by
    rw [show (12:ℕ) = 6*2 from rfl,pow_mul]
    gcongr
  rw [mul_inv, mul_inv]
  gcongr

theorem translated (p : 0 < ‖j‖) (hp : 0 < η) (v : R3) {E : Set R3} (m : MeasurableSet E) :
    joint η {u | v + enlarge j u.1 u.2 ∈ E} ≤ ENNReal.ofReal (4*Real.pi*‖j‖^2*η)⁻¹ * volume E := by
  let S := (fun x => v + x) ⁻¹' E
  have h := measurePreserving_add_left volume v
  have e : volume S = volume E := h.measure_preimage m.nullMeasurableSet
  have ms : MeasurableSet S := h.measurable m
  change joint η ((fun u => enlarge j u.1 u.2) ⁻¹' S) ≤ _
  rw [←Measure.map_apply (enlarged_m _) ms,law p hp,withDensity_apply _ ms,←e,←setLIntegral_const]
  exact lintegral_mono fun _ => bound p hp _

theorem triangular {μ : Measure R3} {X V : R3 → R3} {K : ℝ≥0∞}
    (p : 0 < ‖j‖) (hp : 0 < η) (mx : Measurable X) (mv : Measurable V)
    (h : μ.map X ≤ K • volume) :
    (μ.prod (joint η)).map (fun u => (X u.1,V u.1 + enlarge j u.2.1 u.2.2)) ≤
      (ENNReal.ofReal (4*Real.pi*‖j‖^2*η)⁻¹ * K) • volume := by
  have := independent hp
  let L := ENNReal.ofReal (4*Real.pi*‖j‖^2*η)⁻¹
  have mt : Measurable (fun u : R3 × ℝ × SO => (X u.1,V u.1 + enlarge j u.2.1 u.2.2)) :=
    (mx.comp measurable_fst).prodMk ((mv.comp measurable_fst).add ((enlarged_m j).comp measurable_snd))
  apply Measure.le_iff.mpr
  intro E m
  let F := fun x => volume (Prod.mk x ⁻¹' E)
  have mf : Measurable F := measurable_measure_prodMk_left m
  rw [Measure.map_apply mt m,Measure.prod_apply (mt m),smul_apply,smul_eq_mul,
    Measure.volume_eq_prod,Measure.prod_apply m]
  refine le_trans (b:=∫⁻ v, L * F (X v) ∂μ)
    (lintegral_mono fun v => translated p hp (V v) (measurable_prodMk_left (x:=X v) m)) ?_
  have cm : Measurable (fun v => F (X v)) := mf.comp mx
  rw [lintegral_const_mul _ cm, ←lintegral_map mf mx,mul_assoc]
  exact mul_le_mul_right ((lintegral_mono' h le_rfl).trans_eq (by rw [lintegral_smul_measure];rfl)) _

end
end CoulombR12.JumpDensity
