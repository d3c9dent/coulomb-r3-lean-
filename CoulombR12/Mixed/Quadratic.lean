import CoulombR3.Section2.MixedSubinterval

/-! Cauchy–Schwarz on an arbitrary part of the common stopped interval. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Mixed
open CoulombR3.Section2.Repeat
variable {N K c s u v p Q τ a b L C I I' : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}

def kick (N : ℝ) (r : ℝ → ℝ) (J : Set ℝ) := ∫ t in J, (N * r t ^ 2)⁻¹

theorem kick_nonneg (hn : 0 < N) (r : ℝ → ℝ) (J : Set ℝ) :
    0 ≤ kick N r J := integral_nonneg fun _ => by positivity

theorem integrable (hn : 0 < N) (R : Regular s r) (h : J ⊆ Icc 0 s) (d : ℕ) :
    IntegrableOn (fun t => (N * r t ^ d)⁻¹) J := by
  have hc : ContinuousOn (fun t => (N * r t ^ d)⁻¹) (Icc 0 s) :=
    (continuousOn_const.mul (R.cont.pow d)).inv₀ fun t ht =>
      (mul_pos hn (pow_pos (R.pos t ht) d)).ne'
  exact (hc.integrableOn_compact isCompact_Icc).mono_set h

theorem kick_le (hn : 0 < N) (R : Regular s r) (h : J ⊆ Icc 0 s) :
    kick N r J ≤ impulse N s r :=
  setIntegral_mono_set (integrable hn R Subset.rfl 2) (Eventually.of_forall fun _ => by positivity)
    h.eventuallySubset

theorem product_int (hn : 0 < N) (R : Regular s r) (G : Regular u q)
    (h : J ⊆ Icc 0 s) (h' : J ⊆ Icc 0 u) :
    IntegrableOn (fun t => (N * r t * q t)⁻¹) J := by
  have a : Icc (0:ℝ) (min s u) ⊆ Icc 0 s := Icc_subset_Icc_right (min_le_left s u)
  have b : Icc (0:ℝ) (min s u) ⊆ Icc 0 u := Icc_subset_Icc_right (min_le_right s u)
  have hc : ContinuousOn (fun t => (N * r t * q t)⁻¹) (Icc 0 (min s u)) :=
    ((continuousOn_const.mul (R.cont.mono a)).mul (G.cont.mono b)).inv₀ fun t ht =>
      (mul_pos (mul_pos hn (R.pos t (a ht))) (G.pos t (b ht))).ne'
  exact (hc.integrableOn_compact isCompact_Icc).mono_set
    fun t ht => ⟨(h ht).1,le_min (h ht).2 (h' ht).2⟩

theorem schwarz (hn : 0 < N) (R : Regular s r) (G : Regular u q)
    (meas : MeasurableSet J) (h : J ⊆ Icc 0 s) (h' : J ⊆ Icc 0 u) :
    (∫ t in J, (N * r t * q t)⁻¹) ≤ Real.sqrt (kick N r J * kick N q J) := by
  let y := ∫ t in J, (N * r t * q t)⁻¹
  have quad (x : ℝ) : 0 ≤ kick N r J * (x*x) + (-2*y)*x + kick N q J := by
    rw [mul_comm _ (x*x),mul_right_comm (-2),show -2*x*y = -2*x*(∫ t in J, (N * r t * q t)⁻¹) by rfl]
    unfold kick
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add ((integrable hn R h 2).const_mul _) ((product_int hn R G h h').const_mul _),
      ← integral_add (f := fun t => x*x*(N*r t^2)⁻¹ + -2*x*(N*r t*q t)⁻¹) (((integrable hn R h 2).const_mul _).add
        ((product_int hn R G h h').const_mul _)) (integrable hn G h' 2)]
    apply setIntegral_nonneg meas
    intro t ht
    have := R.pos t (h ht)
    have := G.pos t (h' ht)
    exact (div_nonneg (sq_nonneg (x/r t - 1/q t)) hn.le).trans_eq (by field_simp; ring)
  have d := discrim_le_zero quad
  unfold discrim at d
  have sq : y ^ 2 ≤ kick N r J * kick N q J := by linarith
  exact (le_abs_self y).trans ((Real.sqrt_sq_eq_abs y).symm.le.trans (Real.sqrt_le_sqrt sq))

end Passages.Mixed
end
end CoulombR12
