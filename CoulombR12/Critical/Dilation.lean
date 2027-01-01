import CoulombR12.Directional.Close

/-! Time changes on H¹₀ tests preserve traces and scale the kinetic cost. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Critical
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open Directional
variable {U : ℝ} {Q : Density U} {u : ℝ → R3}
attribute [local irreducible] Density.J m

/-- Time dilation on weak derivatives. -/
def dilate (r : ℝ) (u : ℝ → R3) (t : ℝ) := r • u (r*t)

lemma primitive (r : ℝ) (u : ℝ → R3) (t : ℝ) :
    path (dilate r u) t = path u (r*t) := by
  unfold path dilate
  rw [intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_mul_left,mul_zero]

lemma squared (r : ℝ) (u : ℝ → R3) :
    (fun t => ‖dilate r u t‖^2) = (fun t => r^2*‖u (r*t)‖^2) := by
  funext t
  rw [dilate,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

theorem map (h : Trial u S) (rp : 0 < r) (he : r*U = S) : Trial (dilate r u) U := by
  have s : S/r = U := by rw [← he,mul_div_cancel_left₀ _ rp.ne']
  have i := h.int.comp_mul_left (c:=r)
  have j := h.sq.comp_mul_left (c:=r)
  rw [zero_div,s] at i j
  refine ⟨⟨i.smul r,?_⟩,?_⟩
  · rw [squared];exact j.const_mul _
  rw [primitive,he,h.trace]

theorem cost (u : ℝ → R3) (rp : 0 < r) (he : r*U = S) :
    kinetic (dilate r u) U = r * kinetic u S := by
  unfold kinetic
  rw [squared,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun t => ‖u t‖^2) rp.ne',smul_eq_mul,mul_zero,he]
  field_simp

lemma inverse (u : ℝ → R3) (rp : 0 < r) : dilate r⁻¹ (dilate r u) = u := by
  funext t
  simp only [dilate,← mul_assoc,mul_inv_cancel₀ rp.ne',one_mul,inv_smul_smul₀ rp.ne']

end
end CoulombR12.Critical
