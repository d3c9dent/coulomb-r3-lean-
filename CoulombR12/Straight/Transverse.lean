import CoulombR12.Straight.Impact

/-! Failure of square integrability on an actual impact plane. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Straight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval ContDiff
variable {n : ℕ} {t u b r d w N : ℝ} {p v : R3}

open scoped InnerProductSpace

abbrev plane (v : R3) := ↥((ℝ ∙ v)ᗮ)

lemma dimension (wp : 0 < ‖v‖) : Module.finrank ℝ (plane v) = 2 := by
  have q := (ℝ ∙ v).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (norm_pos_iff.mp wp)] at q
  norm_num [R3] at q
  unfold plane
  omega

lemma borderline (wp : 0 < ‖v‖) (rp : 0 < r) :
    ¬ IntegrableOn (fun z : plane v => (‖z‖^2)⁻¹) (ball 0 r) := by
  have := Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank ℝ (plane v) by rw [dimension wp];decide)
  rw [integrableOn_fun_norm_addHaar (f:=fun x : ℝ => (x^2)⁻¹) volume,dimension wp]
  intro h
  have j : IntegrableOn (fun t : ℝ => t ^ (-1:ℝ)) (Ioo 0 r) := by
    apply h.congr_fun _ measurableSet_Ioo
    intro x hx
    have xp := hx.1
    simp only [smul_eq_mul,Real.rpow_neg_one,Nat.reduceSub,pow_one]
    field_simp
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff rp] at j
  exact lt_irrefl _ j

/-- The squared integral of the impulse diverges on every open disk
of the impact plane, even after the odd part has canceled. -/
theorem transverse (wp : 0 < ‖v‖) (np : 0 < N) (rp : 0 < r) :
    ¬ IntegrableOn (fun z : plane v =>
      ‖(1/N) • (∫ t : ℝ, coulombK (z.val+t • v))‖^2) (ball 0 r) := by
  have := Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank ℝ (plane v) by rw [dimension wp];decide)
  intro h
  apply borderline wp rp
  apply (h.const_mul ((N*‖v‖/2)^2)).congr
  have u : ∀ᵐ z : plane v ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_of_ae u] with z hz
  have m : 0 < ‖z.val‖ := norm_pos_iff.mpr (fun a => hz (Subtype.ext a))
  have l := Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property
  change (N*‖v‖/2)^2 * ‖(1/N) • (∫ t : ℝ, coulombK (z.val+t • v))‖^2 = (‖z.val‖^2)⁻¹
  rw [impulse_norm l m wp np]
  field_simp

end
end CoulombR12.Straight
