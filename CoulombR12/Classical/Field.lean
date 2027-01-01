import CoulombR3.Section2.JetField

/-! R12 §1.1. Differentiating the field one more time requires only a Lipschitz
phase gradient. Rademacher is applied at the translated integration point for
each fixed spatial base point. The exceptional set may depend on that point. -/

open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology NNReal
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
open CoulombR3.Section2.Background.Picard
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {G E : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {R C T t : ℝ} {g : ℝ → PhasePoint → G}

theorem convolution_hasFDerivAt (h : CompactJet R C T g)
    (L : R3 →L[ℝ] G →L[ℝ] E) (ht : t ∈ Icc 0 T)
    (hl : ∀ u v, ‖g t u - g t v‖ ≤ C * ‖u-v‖) (x : R3) :
    HasFDerivAt (convK L g t)
      (convK (liftK L) (fun r => fderiv ℝ (g r)) t x) x := by
  let : (volume : Measure PhasePoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  have lip : LipschitzWith ⟨C,h.pos⟩ (g t) :=
    LipschitzWith.of_dist_le_mul fun u v => by
      rw [dist_eq_norm, dist_eq_norm]
      exact hl u v
  let D := term (liftK L) (fun r => fderiv ℝ (g r)) t x
  have md : AEStronglyMeasurable D volume := by
    exact (show Continuous (fun p : R3 × (PhasePoint →L[ℝ] G) =>
        liftK L p.1 p.2) by fun_prop).measurable.comp
      ((km.comp measurable_fst).prodMk
        ((measurable_fderiv ℝ (g t)).comp (flipAt x).measurable)) |>.aestronglyMeasurable
  have nn := mul_nonneg (norm_nonneg L) h.pos
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip' (F := term L g t)
    (F' := D) (ball_mem_nhds x one_pos) (fun y _ => h.meas L ht y) (h.int L ht x)
    md (Eventually.of_forall ?_) (major_int R (‖L‖ * C) x) ?_).2
  · intro z y hy
    simp only [term, ← map_sub]
    have eq : ‖flipAt y z - flipAt x z‖ = ‖y-x‖ := by
      change ‖((y-z.1,z.2) : PhasePoint) - (x-z.1,z.2)‖ = _
      simp [Prod.norm_def,sub_sub_sub_cancel_right]
    have b := Jet.act (L.le_opNorm (coulombK z.1)) (hl (flipAt y z) (flipAt x z))
    rw [eq,show ‖L‖ * ‖coulombK z.1‖ * (C * ‖y-x‖) =
      ‖L‖ * C * ‖y-x‖ * ‖coulombK z.1‖ by ring] at b
    rw [show major R (‖L‖ * C) x z * ‖y-x‖ =
        major R (‖L‖ * C * ‖y-x‖) x z by unfold major; ring]
    by_cases e : g t (flipAt y z) = 0
    · refine major_dom (mul_nonneg nn (norm_nonneg _)) (by simp : dist x x ≤ 1) z b ?_
      intro ne
      exact h.supp t ht _ (fun e' => by simp [e,e'] at ne)
    exact major_dom (mul_nonneg nn (norm_nonneg _)) (mem_ball.mp hy).le z b
      (fun _ => h.supp t ht _ e)
  · filter_upwards [(flip_vol x).quasiMeasurePreserving.ae
      (lip.ae_differentiableAt (μ := volume))] with z hz
    have he : HasFDerivAt (fun w => flipAt w z) incX x :=
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z.1).prodMk (hasFDerivAt_const _ _)
    exact (L (coulombK z.1)).hasFDerivAt.comp x (hz.hasFDerivAt.comp x he)

theorem convolution_bound_second (h : CompactJet R C T g)
    (L : R3 →L[ℝ] G →L[ℝ] E) (ht : t ∈ Icc 0 T)
    (hl : ∀ u v, ‖g t u - g t v‖ ≤ C * ‖u-v‖) (x : R3) :
    ‖convK (liftK L) (fun r => fderiv ℝ (g r)) t x‖ ≤ 2 * Jet.cap L C R := by
  rw [← (convolution_hasFDerivAt h L ht hl x).fderiv]
  have pos : 0 ≤ 2 * Jet.cap L C R :=
    mul_nonneg (by norm_num) ((norm_nonneg _).trans (Jet.convolution_bound h L ht x))
  exact norm_fderiv_le_of_lipschitz ℝ (x₀ := x)
    (show LipschitzWith ⟨_,pos⟩ (convK L g t) from
      LipschitzWith.of_dist_le_mul fun u v => by
        rw [dist_eq_norm,dist_eq_norm]
        exact Jet.convolution_lip h L ht hl u v)
end
end CoulombR12
