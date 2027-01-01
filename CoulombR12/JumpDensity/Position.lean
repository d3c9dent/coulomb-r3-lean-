import CoulombR12.Jump.Space
import CoulombR3.Section2.RoughCutMatrix
import CoulombR3.Section2.RoughCutDensity
import CoulombR12.ScatteringLaw.Average

/-! Position density on the union of good inverse charts before the jump, with the inverse-speed weight. -/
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

def coefficient (P : Density T) (R : ℝ) := (12*R*(1+Fork.remainder P)+1)^3

lemma coeff_nn (P : Density T) (tn : 0 ≤ T) (rn : 0 ≤ R) : 0 ≤ coefficient P R := by
  have := Fork.remainder_nn P tn
  unfold coefficient
  positivity

lemma restricted (k : Fork.Leg P) (σ R δ : ℝ) :
    (roughPinVelocityLaw R).restrict (Jump.good k σ R δ) =
      (volume.restrict (Jump.good k σ R δ)).withDensity (fun v => ENNReal.ofReal ‖v‖⁻¹) := by
  have sub : Jump.good k σ R δ ⊆ closedBall 0 R :=
    fun _ m => mem_closedBall_zero_iff.mpr m.2.1
  ext E m
  rw [Measure.restrict_apply m,roughPinVelocityLaw,withDensity_apply _ (m.inter (Jump.good_meas k σ R δ)),
    Measure.restrict_restrict (m.inter (Jump.good_meas k σ R δ)),
    inter_eq_self_of_subset_left (inter_subset_right.trans sub),withDensity_apply _ m,
    Measure.restrict_restrict m]

theorem position (k : Fork.Leg P) (h : σ ∈ Icc 0 T) (dp : 0 < δ) (du : δ ≤ 1) (rn : 0 ≤ R) :
    ((roughPinVelocityLaw R).restrict (Jump.good k σ R δ)).map (fun v => (k.parent v σ).1) ≤
      ENNReal.ofReal (coefficient P R / δ^7) • volume := by
  let X := fun v => (k.parent v σ).1
  let S := Jump.good k σ R δ
  have mx : Measurable X := (Jump.incoming k h).fst.measurable
  have d (v : R3) : HasFDerivAt X (fderiv ℝ X v) v := by
    obtain ⟨_,_,_,_,g,_⟩ := k.parent_variational v
    exact (g σ h).1.differentiableAt.hasFDerivAt
  have tay (x y : R3) : ‖X y-X x-fderiv ℝ X x (y-x)‖ ≤ Fork.remainder P*‖y-x‖^2 :=
    k.parent_taylor h x y (d x)
  have expand (v : R3) (hv : v ∈ S) (w : R3) : δ * ‖w‖ ≤ ‖fderiv ℝ X v w‖ := by
    by_cases e : w = 0
    · simp [e]
    have b : ¬Fork.singular (fderiv ℝ X v) (2*δ) := fun l => hv.2.2 ⟨h,l⟩
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith : δ ≤ 2*δ) (norm_nonneg w))
      (lt_of_not_ge (fun z => b ⟨w,e,z⟩)).le
  have l := Fork.remainder_nn P (h.1.trans h.2)
  obtain ⟨q,n,U,small,mU,cov,diam,total⟩ := rough_good_cut_charts rn l dp du
  have sub : S ⊆ ⋃ i, U i := fun _ a => cov (mem_closedBall_zero_iff.mpr a.2.1)
  have inj (i : Fin n) : InjOn X (S ∩ U i) :=
    roughCut_position_injective dp l small (fun _ a _ b => diam i _ a.2 _ b.2)
      (fun _ a => expand _ a.1) (fun _ _ _ _ => tay _ _)
  rw [restricted k σ]
  refine (roughCut_map_density volume U (inv_nonneg.mpr dp.le) (pow_pos dp 3) mx
    (Jump.good_meas k σ R δ) mU sub (fun v _ => (d v).hasFDerivWithinAt) inj
    (fun v hv => rough_cut_det_of_expansion _ dp.le (expand v hv))
    (fun _ a => ENNReal.ofReal_le_ofReal (inv_anti₀ dp a.1))).trans ?_
  apply Measure.le_iff.mpr
  intro E _
  rw [smul_apply,smul_eq_mul,smul_apply,smul_eq_mul]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right total
    (by positivity : 0 ≤ δ⁻¹)) (by positivity : 0 ≤ δ^3)).trans_eq ?_
  unfold coefficient
  field_simp

end
end CoulombR12.JumpDensity
