import CoulombR12.SecantMass.Piece

/-! The two-term secant inequality with the exact powers of each mass. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SecantMass
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Repeat Passages.Mixed
variable {N K s u : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}

/-- Exactly the two terms of (eq:mixholder) on any measurable part of
the common time interval. This includes the case of zero mass. -/
theorem holder (hn : 0 < N) (hk : 0 ≤ K) (R : Regular s r) (G : Regular u q)
    (me : MeasurableSet J) (l : J ⊆ Icc 0 s) (m : J ⊆ Icc 0 u) :
    (∫ t in J, secantKernel K N (r t) (q t)) ≤
      K * (mass N r J ^ (2/3:ℝ) * mass N q J ^ (1/3:ℝ) +
           mass N r J ^ (1/3:ℝ) * mass N q J ^ (2/3:ℝ)) := by
  calc
    _ = ∫ t in J, K * ((N*r t^2*q t)⁻¹ + (N*q t^2*r t)⁻¹) := by
      apply setIntegral_congr_fun me
      intro t ht
      have := R.pos t (l ht)
      have := G.pos t (m ht)
      unfold secantKernel
      field_simp
    _ ≤ _ := by
      rw [integral_const_mul,integral_add (piece_int hn R G l m)
        (piece_int hn G R m l),mul_comm ((mass N r J)^(1/3:ℝ))]
      exact mul_le_mul_of_nonneg_left (add_le_add (piece hn R G me l m)
        (piece hn G R me m l)) hk

lemma mass_positive (hn : 0 < N) (R : Regular s r)
    (me : MeasurableSet J) (l : J ⊆ Icc 0 s) : 0 ≤ mass N r J :=
  setIntegral_nonneg me fun t ht => by positivity [R.pos t (l ht)]

lemma mass_mono (hn : 0 < N) (R : Regular s r)
    {I : Set ℝ} (sub : I ⊆ J) (me : MeasurableSet J) (l : J ⊆ Icc 0 s) :
    mass N r I ≤ mass N r J := by
  apply setIntegral_mono_set (Passages.Mixed.integrable hn R l 3) _ sub.eventuallySubset
  filter_upwards [ae_restrict_mem me] with t ht
  exact inv_nonneg.mpr (mul_nonneg hn.le (pow_nonneg (R.pos t (l ht)).le 3))

/-- The two masses on the right of (eq:mixholder) can use their own
prefix lengths. B need not be contained in either positive-time interval. -/
theorem mixholder (hn : 0 < N) (hk : 0 ≤ K) (R : Regular s r) (G : Regular u q)
    {B : Set ℝ} (me : MeasurableSet B) :
    let D := mass N r (B ∩ Icc 0 s)
    let D' := mass N q (B ∩ Icc 0 u)
    (∫ t in B ∩ Icc 0 (min s u), secantKernel K N (r t) (q t)) ≤
      K * (D ^ (2/3:ℝ) * D' ^ (1/3:ℝ) + D ^ (1/3:ℝ) * D' ^ (2/3:ℝ)) := by
  let I := B ∩ Icc 0 (min s u)
  have mi : MeasurableSet I := me.inter measurableSet_Icc
  have a : I ⊆ B ∩ Icc 0 s := inter_subset_inter_right B (Icc_subset_Icc_right (min_le_left s u))
  have b : I ⊆ B ∩ Icc 0 u := inter_subset_inter_right B (Icc_subset_Icc_right (min_le_right s u))
  have x : I ⊆ Icc 0 s := a.trans inter_subset_right
  have y : I ⊆ Icc 0 u := b.trans inter_subset_right
  have ra := mass_mono hn R a (me.inter measurableSet_Icc) inter_subset_right
  have qb := mass_mono hn G b (me.inter measurableSet_Icc) inter_subset_right
  have rp := mass_positive hn R mi x
  have qp := mass_positive hn G mi y
  have r' := rp.trans ra
  have q' := qp.trans qb
  refine (holder hn hk R G mi x y).trans ?_
  gcongr

end
end CoulombR12.SecantMass
