import CoulombR12.JumpDensity.Phase
import CoulombR12.Jump.Outer

/-! All original hits survive the independent increase of the radius. Apply phase volume and the time grid. -/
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

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {T σ R D : ℝ} {P : Density T} {k : Fork.Leg P} {U : Set (R3 × SO)} {Z : ℝ → R3}

def drop (u : R3 × ℝ × SO) := (u.1,u.2.2)

lemma projection (μ : Measure R3) [SFinite μ] (hp : 0 < η) :
    MeasurePreserving drop (μ.prod (joint η)) (μ.prod haar) := by
  have := normalized hp
  have := independent hp
  exact (MeasurePreserving.id μ).prod measurePreserving_snd

lemma radius_support (μ : Measure R3) [SFinite μ] (hp : 0 < η) :
    ∀ᵐ u ∂μ.prod (joint η), u.2.1 ∈ Icc 0 η := by
  have := normalized hp
  have q : ∀ᵐ t ∂radial η, t ∈ Icc 0 η :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  have l : ∀ᵐ u ∂joint η, u.1 ∈ Icc 0 η :=
    Measure.quasiMeasurePreserving_fst.ae q
  exact Measure.quasiMeasurePreserving_snd.ae l

def tariff (P : Density T) (R D : ℝ) :=
  coefficient P R * Branch.price T (Jump.speed P D) * (growth P+1)^2 / (4*Real.pi)

theorem enlarged_hit (h : σ ∈ Icc 0 T) (dp : 0 < δ) (du : δ ≤ 1)
    (rp : 0 < R) (dn : 0 ≤ D) (hp : 0 < η) (c : 1 ≤ C) (pu : (growth P+1)*(C*η) ≤ 1)
    (big : δ^6 ≤ ‖j‖) (f : Branch.Speed Z T D) (m : MeasurableSet U)
    (g : ∀ e ∈ U, e.1 ∈ Jump.good k σ R δ)
    (u : ∀ e ∈ U, Jump.phase k σ j e ∈ Jump.visits P Z σ D (C*η)) :
    ((roughPinVelocityLaw R).prod haar) U ≤ ENNReal.ofReal (tariff P R D * C^2 * η / δ^19) := by
  have := Fork.velocity_finite rp
  let μ := (roughPinVelocityLaw R).restrict (Jump.good k σ R δ)
  have μU : ((roughPinVelocityLaw R).prod haar) U = (μ.prod haar) U := by
    have v : U ⊆ Jump.good k σ R δ ×ˢ (univ : Set SO) := fun e he => ⟨g e he,trivial⟩
    unfold μ
    rw [Measure.restrict_prod_eq_prod_univ,Measure.restrict_apply m,
      inter_eq_self_of_subset_left v]
  let S := (Jump.endpoint P h f).ok ((growth P+1)*(C*η))
  have tn := h.1.trans h.2
  have gr := growth_pos P
  have cp := zero_lt_one.trans_le c
  have ce := le_mul_of_one_le_left hp.le c
  have h1 : C*η ≤ 1 := le_trans (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ growth P+1)) pu
  have lo := coeff_nn P tn rp.le
  have sn := dn.trans (Jump.speed_le P tn D)
  have sub : (drop ⁻¹' U) ≤ᵐ[μ.prod (joint η)] (post k σ j ⁻¹' S) := by
    filter_upwards [radius_support μ hp] with w hw
    intro e
    exact Jump.survives h f (u (drop w) e) h1 _
      ((phase_displacement ((pow_pos dp 6).trans_le big) hw).trans ce)
  rw [μU,←(projection μ hp).measure_preimage m.nullMeasurableSet]
  have v := Measure.le_iff'.mp (phase k h dp du rp.le hp big) S
  rw [smul_apply,smul_eq_mul] at v
  have b := (Jump.endpoint P h f).cost tn sn (by positivity) pu
  refine (measure_mono_ae sub).trans
    ((Measure.le_map_apply (post_m k h j).aemeasurable S).trans
      (v.trans ((mul_le_mul_right b _).trans_eq ?_)))
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have := Real.pi_pos
  unfold tariff
  field_simp

end
end CoulombR12.JumpDensity
