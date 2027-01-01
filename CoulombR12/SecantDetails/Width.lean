import CoulombR12.SecantDetails.Moment

/-! Two-sided width comparison and the supremum over just the actual time set J. No nonemptiness of J is required. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SecantDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Repeat
open Passages Passages.Mixed
variable {N K c s u v p Q τ a b L R C I I' : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}
set_option synthInstance.maxSize 8192

def weighted (K N p Q τ : ℝ) (r q : ℝ → ℝ) (J : Set ℝ) :=
  ∫ t in J, (1 + |t-τ|/(p/Q)) * secantKernel K N (r t) (q t)
def ceiling (q : ℝ → ℝ) (J : Set ℝ) := sSup ((fun t => (q t)⁻¹) '' J)

lemma attained_bound (G : Regular u q) (m : J ⊆ Icc 0 u) {t : ℝ} (ht : t ∈ J) :
    (q t)⁻¹ ≤ ceiling q J := by
  have g := G.cont.inv₀ (fun t ht => (G.pos t ht).ne')
  exact le_csSup ((isCompact_Icc.image_of_continuousOn g).bddAbove.mono
    (Set.image_mono m)) (Set.mem_image_of_mem _ ht)

variable (np : 0 < N) (F : Regular s r) (G : Regular u q)
    (l : J ⊆ Icc 0 s) (m : J ⊆ Icc 0 u) (me : MeasurableSet J)
include np F G l m me

theorem compare (kp : 0 ≤ K) (pp : 0 < p) (qp : 0 < Q)
    (near : ∀ t ∈ J, c*(p+Q*|t-τ|) ≤ r t ∧ r t ≤ C*(p+Q*|t-τ|)) :
    c * weighted K N p Q τ r q J ≤ radial K N r q J / p ∧
    radial K N r q J / p ≤ C * weighted K N p Q τ r q J := by
  have v : ContinuousOn (fun t => 1 + |t-τ|/(p/Q)) (Icc 0 s) := by fun_prop
  have d := times np F G l m K v
  have e := (times np F G l m K F.cont).div_const p
  have h (t : ℝ) : 1 + |t-τ|/(p/Q) = (p+Q*|t-τ|)/p := by field_simp
  have nn (t) (ht : t ∈ J) : 0 ≤ secantKernel K N (r t) (q t) :=
    by unfold secantKernel; positivity [F.pos t (l ht),G.pos t (m ht)]
  unfold weighted radial
  rw [←integral_div,←integral_const_mul,←integral_const_mul C]
  constructor
  · refine setIntegral_mono_on (d.const_mul _) e me ?_
    intro t ht
    rw [h,← mul_assoc,←mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (near t ht).1 (nn t ht)) pp.le
  · refine setIntegral_mono_on e (d.const_mul _) me ?_
    intro t ht
    rw [h,← mul_assoc,←mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (near t ht).2 (nn t ht)) pp.le

theorem trace (kp : 0 ≤ K) :
    radial K N r q J ≤ K * (ceiling q J / N * (∫ t in J, (r t)⁻¹) + kick N q J) := by
  have e : IntegrableOn (fun t => (r t)⁻¹) J :=
    ((F.cont.inv₀ (fun t ht => (F.pos t ht).ne')).integrableOn_compact isCompact_Icc).mono_set l
  rw [radial_eq np F G l m me K,←integral_const_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) kp
  refine setIntegral_mono_on (product_int np F G l m)
    (e.const_mul _) me ?_
  intro t ht
  have a := attained_bound G m ht
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right a np.le) (inv_nonneg.mpr (F.pos t (l ht)).le))

end
end CoulombR12.SecantDetails
