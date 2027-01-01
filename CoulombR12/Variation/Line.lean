import CoulombR12.Variation.Flight

/-! Affine corrections, endpoint costs and uniform bounds on the interpolant. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Variation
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
open Returns (growth growth_pos growth_one)
open Directional
variable {u f g h i j : ℝ → R3}
attribute [local irreducible] m

def line (a : ℝ) (v w : R3) (t : ℝ) := v + (t-a) • w

@[simp] lemma at_left (a : ℝ) (v w : R3) : line a v w a = v := by simp [line]
lemma line_cont (a : ℝ) (v w : R3) : Continuous (line a v w) := by unfold line;fun_prop
lemma line_deriv (a : ℝ) (v w : R3) (t : ℝ) : HasDerivAt (line a v w) w t := by
  simpa only [one_smul,line] using!
    (((hasDerivAt_id' t).sub_const a).smul_const w).const_add v

lemma line_arc (a : ℝ) (v w : R3) (h : b ≤ c) :
    Arc (line a v w) (fun _ => w) b c :=
  Arc.smooth h (line_cont _ _ _).continuousOn continuousOn_const
    (fun t _ => line_deriv _ _ _ t)

lemma constant_bound (x : Arc f u a b) (ha : 0 ≤ a) (hb : b ≤ T)
    (q : ∀ t ∈ Icc a b, integrand P 0 f u t ≤ C) :
    score P 0 f u a b ≤ (b-a)*C := by
  have h := intervalIntegral.integral_mono_on x.le (x.int P 0 ha hb)
    intervalIntegrable_const q
  simpa only [intervalIntegral.integral_const,smul_eq_mul,score] using h

lemma end_cost (ha : 0 ≤ a) (h : b ≤ c) (hb : 0 ≤ b) (hc : c ≤ T) (aT : a ≤ T)
    (w : R3) : score P 0 (line a 0 w) (fun _ => w) b c ≤
      (c-b) * ((1+P.M*T^2)*‖w‖^2) := by
  apply constant_bound (line_arc _ _ _ h) hb hc
  intro t ht
  have q := Icc_subset_Icc hb hc ht
  have y : ‖line a 0 w t‖ ≤ T*‖w‖ := by
    rw [line,zero_add,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [q.1],by linarith [q.2]⟩)
      (norm_nonneg _)
  have k := (upper P q _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) y 2) P.m_nonneg)
  simp only [integrand,sub_zero,one_mul]
  linarith only [k]

def slope (a b : ℝ) (v w : R3) := (b-a)⁻¹ • (w-v)

lemma at_right (h : a < b) (v w : R3) : line a v (slope a b v w) b = w := by
  rw [line,slope,smul_inv_smul₀ (sub_pos.mpr h).ne',add_sub_cancel]

lemma slope_norm (d0 : 0 < d) (h : d ≤ b-a) (v w : R3) :
    ‖slope a b v w‖ ≤ d⁻¹*(‖v‖+‖w‖) := by
  rw [slope,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (d0.trans_le h))]
  exact mul_le_mul (inv_anti₀ d0 h)
    ((norm_sub_le w v).trans_eq (add_comm _ _)) (norm_nonneg _) (by positivity)

lemma line_norm (ha : 0 ≤ a) (hb : b ≤ T) (ht : t ∈ Icc a b)
    (d0 : 0 < d) (h : d ≤ b-a) (v w : R3) :
    ‖line a v (slope a b v w) t‖ ≤ (1+T*d⁻¹)*(‖v‖+‖w‖) := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)]
  have i : t-a ≤ T := by linarith [ht.2]
  have m := mul_le_mul i (slope_norm d0 h v w) (norm_nonneg _)
    (ha.trans (ht.1.trans (ht.2.trans hb)))
  linarith only [m,norm_nonneg w]

end
end CoulombR12.Variation
