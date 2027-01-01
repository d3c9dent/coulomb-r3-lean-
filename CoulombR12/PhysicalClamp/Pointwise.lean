import CoulombR12.PhysicalClamp.Curves

/-! Lipschitz comparison against the unmodified Kepler orbit wherever the lower cone test holds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PhysicalClamp
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
variable {a b T s t u H G p q Q N c C D L M β ε : ℝ} {K : KeplerSolution}

open ClampedField
variable (R : Scale) (h : R.small ≤ 1/4)
    {y v : R3} {σ : ℝ}

lemma dist_time (hs : s ∈ Icc 0 K.T) (ht : t ∈ Icc 0 K.T) : |t-s| ≤ K.T :=
  abs_le.mpr ⟨by linarith [hs.2,ht.1],by linarith [hs.1,ht.2]⟩

lemma matched (hs : s ∈ Icc 0 K.T) (ht : t ∈ Icc 0 K.T) :
    field R h K s t = R.force |t-s| (pos R h K s t) :=
  R.matched K.hT _ h (dist_time hs ht) _

lemma on_shell (e : K.N = R.n) (m : t ∈ RetainedForce.safe K s R.c R.p R.q) :
    R.force |t-s| (K.z t) = K.N⁻¹ • coulombK (K.z t) := by
  rw [Scale.force,ClampedField.agrees (R.rad (abs_nonneg (t-s))) m.2,e]

lemma lipschitz (e : K.N = R.n) (hs : s ∈ Icc 0 K.T)
    (m : t ∈ RetainedForce.safe K s R.c R.p R.q) :
    ‖diff R h K s t‖ ≤ (2*(R.slope/R.p^3))*‖pos R h K s t - K.z t‖ := by
  rw [diff,matched R h hs m.1,div_eq_mul_inv,←smul_smul,←on_shell R e m,
    ←smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (R.varied (abs_nonneg (t-s)) _ _).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact div_le_div_of_nonneg_left R.slope_pos.le (pow_pos R.hp 3)
    (pow_le_pow_left₀ R.hp.le (le_add_of_nonneg_right
      (mul_nonneg R.hq.le (abs_nonneg _))) 3)

end
end CoulombR12.PhysicalClamp
