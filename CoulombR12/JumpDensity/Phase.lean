import CoulombR12.JumpDensity.Position
import CoulombR12.JumpDensity.Translate
import CoulombR12.Jump.Product

/-! Domination of the full post-jump phase law at the exact loss δ⁻¹⁹ η⁻¹. -/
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

def post (k : Fork.Leg P) (σ : ℝ) (j : R3) (u : R3 × ℝ × SO) : PhasePoint :=
  ((k.parent u.1 σ).1,(k.parent u.1 σ).2 + enlarge j u.2.1 u.2.2)

lemma post_m (k : Fork.Leg P) (h : σ ∈ Icc 0 T) (j : R3) : Measurable (post k σ j) :=
  ((Jump.incoming k h).fst.measurable.comp measurable_fst).prodMk
    (((Jump.incoming k h).snd.measurable.comp measurable_fst).add ((enlarged_m j).comp measurable_snd))

lemma phase_displacement (p : 0 < ‖j‖) {u : R3 × ℝ × SO} (ha : u.2.1 ∈ Icc 0 η) :
    dist (Jump.phase k σ j (u.1,u.2.2)) (post k σ j u) ≤ η := by
  rw [Prod.dist_eq,max_le_iff]
  simp only [post, Jump.phase, Prod.fst_add,Prod.snd_add,add_zero,dist_self,dist_add_left]
  exact ⟨ha.1.trans ha.2,(dist_comm ..).trans_le (displacement p ha _).2⟩

lemma power (dp : 0 < δ) (hp : 0 < η) (big : δ^6 ≤ r) (cn : 0 ≤ C) :
    (4*Real.pi*r^2*η)⁻¹ * (C/δ^7) ≤ C/(4*Real.pi*δ^19*η) := by
  apply (mul_le_mul_of_nonneg_right (sharp dp hp big) (div_nonneg cn (pow_nonneg dp.le 7))).trans_eq
  have := Real.pi_pos
  field_simp

theorem phase (k : Fork.Leg P) (h : σ ∈ Icc 0 T) (dp : 0 < δ) (du : δ ≤ 1)
    (rn : 0 ≤ R) (hp : 0 < η) (big : δ^6 ≤ ‖j‖) :
    (((roughPinVelocityLaw R).restrict (Jump.good k σ R δ)).prod (joint η)).map (post k σ j) ≤
      ENNReal.ofReal (coefficient P R / (4*Real.pi*δ^19*η)) • volume := by
  have p := (pow_pos dp 6).trans_le big
  refine (triangular p hp (Jump.incoming k h).fst.measurable (Jump.incoming k h).snd.measurable
    (position k h dp du rn)).trans ?_
  apply Measure.le_iff.mpr
  intro E _
  rw [smul_apply,smul_eq_mul,smul_apply,smul_eq_mul,←ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (power dp hp big
    (coeff_nn P (h.1.trans h.2) rn))) _

end
end CoulombR12.JumpDensity
