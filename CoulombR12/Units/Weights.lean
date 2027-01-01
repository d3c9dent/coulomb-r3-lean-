import CoulombR12.Units.Flights

/-! Inverse moments and off-support elastic spheres in a new clock. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
open CoulombR3.Section4.MeanField (Evolution)
open CoulombR3.Section4.Units (Clock phase frame scaled cancel undo phase_inverse phase_apply
  density_law reverse_law)
namespace Units
open Returns
variable {T S b s t r R d η k : ℝ} {P : Density T} {Q : Density S}

def change (b : ℝ) (W : Weights) : Weights where
  θ := W.θ ∘ phase b⁻¹
  Γ := W.Γ ∘ phase b⁻¹
  θ_lip := W.θ_lip.comp (phase b⁻¹).lipschitzWith.locallyLipschitz
  Γ_lip := W.Γ_lip.comp (phase b⁻¹).lipschitzWith.locallyLipschitz
  θ_nn _ := W.θ_nn _
  order _ := W.order _
  Γ_le _ := W.Γ_le _

variable {W : Weights}

theorem mass_rescale (h : Clock b T S) (eq : Q.f = scaled b P.f)
    (m : massCondition W (phaseDensity (P.f 0))) :
    massCondition (change b W) (phaseDensity (Q.f 0)) := by
  have a : MeasurePreserving (phase b) (phaseDensity (P.f 0)) (phaseDensity (Q.f 0)) := by
    rw [eq,scaled,mul_zero]
    exact density_law h.pos (P.jet.slice (left_mem_Icc.mpr h.start.le)).measurable
  intro A ap
  have j : Measurable (fun z => ENNReal.ofReal (W.θ z) ^ (-A)) :=
    W.θ_lip.continuous.measurable.ennreal_ofReal.pow_const _
  exact ((reverse_law h.pos a).lintegral_comp j).trans_lt (m A ap)

def box (b R : ℝ) := (b^2 + b⁻¹)*R

lemma box_pos (bp : 0 < b) (rp : 0 < R) : 0 < box b R := by unfold box; positivity

lemma pos_box (bp : 0 < b) {z : R3} (hz : ‖z‖ ≤ R) : ‖b^2 • z‖ ≤ box b R := by
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (le_add_of_nonneg_right (by positivity)) hz (norm_nonneg _) (by positivity)

lemma vel_box (bp : 0 < b) {z : R3} (hz : ‖z‖ ≤ R) : ‖b⁻¹ • z‖ ≤ box b R := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (le_add_of_nonneg_left (sq_nonneg _)) hz (norm_nonneg _) (by positivity)

lemma scaled_scattering {u v w y : R3} (e : scattering u v w y) (c : ℝ) :
    scattering (c • u) (c • v) (c • w) (c • y) := by
  unfold scattering
  rw [← smul_add,← smul_add,← smul_sub,← smul_sub,norm_smul,norm_smul,e.1,e.2]
  exact ⟨rfl,rfl⟩

theorem elastic_rescale (h : Clock b T S) (eq : Q.f = scaled b P.f)
    (el : elasticCondition W P) : elasticCondition (change b W) Q := by
  intro R rp
  obtain ⟨c,k,cp,k1,g⟩ := el _ (box_pos h.pos rp)
  refine ⟨c,k,cp,k1,?_⟩
  intro s hs x v w u u' hx hv hw hu hu' e
  simp only [change,comp_apply,pre_back h eq hs]
  exact g _ (h.mem hs) _ _ _ _ _ (pos_box h.pos hx) (vel_box h.pos hv)
    (vel_box h.pos hw) (vel_box h.pos hu) (vel_box h.pos hu') (scaled_scattering e _)

end Units
end
end CoulombR12
