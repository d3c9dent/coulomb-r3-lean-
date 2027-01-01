import CoulombR12.OneKernel.Track
import CoulombR12.TwoFee.Base

/-! Time integration after dropping the upper speed test. The two estimates keep their exact q and p powers. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.OneKernel
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {a b c d x y r p q N C D E μ θ ε : ℝ} {X Y : ℝ → PhasePoint} {S : Set ℝ}

/-- The integral of the constant density over the retained set of times. -/
def mass (S : Set ℝ) (p q : ℝ) := ∫⁻ _ in S, TwoFee.unit p q

lemma cost (pp : 0 < p) (qp : 0 < q)
    (size : volume S ≤ ENNReal.ofReal x) :
    mass S p q ≤ ENNReal.ofReal ((p^3*q)⁻¹*x) := by
  rw [mass,setLIntegral_const,TwoFee.unit,ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right size _

lemma thick (ab : a ≤ b) (j : S ⊆ Icc a b) (qp : 0 < q)
    (l : q/8 ≤ p) :
    mass S p q ≤ ENNReal.ofReal (512*(b-a)*(q^4)⁻¹) := by
  have pp : 0 < p := lt_of_lt_of_le (by positivity) l
  refine (cost pp qp ((measure_mono j).trans_eq Real.volume_Icc)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have h := one_div_le_one_div_of_le (by positivity : 0 < (q/8)^3*q)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) l 3) qp.le)
  rw [one_div,one_div] at h
  refine (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ab)).trans_eq ?_
  field_simp
  ring

lemma thin (h : Track a b D X) (k : Track a b E Y)
    (cn : 0 ≤ C) (pp : 0 < p) (qp : 0 < q) (qu : q ≤ 8)
    (j : ∀ t ∈ S, t ∈ Icc a b ∧ ‖(X t).1-(Y t).1‖ ≤ C*p ∧ q/8 ≤ ‖(X t).2-(Y t).2‖) :
    mass S p q ≤ ENNReal.ofReal (64*Fork.dwell (D+E)*C*(p^2*q^3)⁻¹) := by
  refine (cost pp qp (h.duration k j (by positivity) (by positivity) (by linarith))).trans_eq ?_
  congr 1
  field_simp
  ring

end
end CoulombR12.OneKernel
