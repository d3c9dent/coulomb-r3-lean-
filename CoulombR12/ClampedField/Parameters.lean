import CoulombR12.ClampedField.Regularity

/-! Physical units for one force and the small parameter governing dependence on relative velocity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ClampedField
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped ContDiff Interval
variable {d D K L a b c t N p Q H σ : ℝ} {x y z u v : R3}

structure Scale where
  n : ℝ
  c : ℝ
  p : ℝ
  q : ℝ
  hn : 0 < n
  hc : 0 < c
  hp : 0 < p
  hq : 0 < q

namespace Scale
variable (P : Scale)

def radius (s : ℝ) := P.c * (P.p + P.q*s)
def major := 4/(P.n*P.c^2)
def slope := coeff/(P.n*P.c^3)
def small := P.slope/(P.p*P.q^2)
def impulse := P.major/(P.p*P.q)
def moment (t : ℝ) := P.major*Real.log (1+P.q*t/P.p)/P.q^2
def force (s : ℝ) (x : R3) := P.n⁻¹ • cutoff (P.radius s) x

lemma rad (ht : 0 ≤ t) : 0 < P.radius t :=
  mul_pos P.hc (add_pos_of_pos_of_nonneg P.hp (mul_nonneg P.hq.le ht))

lemma maj_pos : 0 < P.major := div_pos (by norm_num) (mul_pos P.hn (pow_pos P.hc _))
lemma slope_pos : 0 < P.slope := div_pos coeff_pos (mul_pos P.hn (pow_pos P.hc _))
lemma small_pos : 0 < P.small := div_pos P.slope_pos (mul_pos P.hp (pow_pos P.hq _))

lemma sized (ht : 0 ≤ t) (x : R3) :
    ‖P.force t x‖ ≤ P.major * (1/(P.p+P.q*t)^2) := by
  rw [force,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr P.hn)]
  apply (mul_le_mul_of_nonneg_left (size (P.rad ht) x) (inv_nonneg.mpr P.hn.le)).trans_eq
  unfold major radius
  simp only [mul_pow,div_eq_mul_inv,mul_inv_rev]
  ring

lemma varied (ht : 0 ≤ t) (x y : R3) :
    ‖P.force t x - P.force t y‖ ≤ P.slope/(P.p+P.q*t)^3 * ‖x-y‖ := by
  rw [force,force,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr P.hn)]
  apply (mul_le_mul_of_nonneg_left (ClampedField.slope (P.rad ht) x y)
    (inv_nonneg.mpr P.hn.le)).trans_eq
  unfold slope radius
  simp only [mul_pow,div_eq_mul_inv,mul_inv_rev]
  ring

end Scale

end
end CoulombR12.ClampedField
