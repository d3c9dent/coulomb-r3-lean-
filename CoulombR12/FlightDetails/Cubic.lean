import CoulombR12.Detail.Separation

/-! The cubic deviation estimate in the local separation proof, with the exact coefficient H. Integrating the linear velocity bound retains the factor one half. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FlightDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

variable {H : ℝ} {Y U g : ℝ → R3}

lemma ramp (h : 0 ≤ H) (a t : ℝ) :
    |(∫ s in a..t, H * |s-a|)| = H*|t-a|^2/2 := by
  rw [intervalIntegral.integral_const_mul,abs_mul,abs_of_nonneg h,sq_abs]
  have e : (∫ s in a..t, s-a) = (t-a)^2/2 := by
    rw [intervalIntegral.integral_sub (f:=fun s : ℝ => s) (continuous_id.intervalIntegrable _ _)
      intervalIntegrable_const,integral_id,intervalIntegral.integral_const,smul_eq_mul]
    ring
  rcases le_total a t with l|l
  · have p : (∫ s in a..t, |s-a|) = ∫ s in a..t, s-a := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le l] at hs
      exact abs_of_nonneg (sub_nonneg.mpr hs.1)
    rw [p,e,abs_of_nonneg (by positivity),mul_div_assoc]
  have p : (∫ s in a..t, |s-a|) = ∫ s in a..t, -(s-a) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_ge l] at hs
    exact abs_of_nonpos (sub_nonpos.mpr hs.2)
  rw [p,intervalIntegral.integral_neg,e,abs_neg,abs_of_nonneg (by positivity),mul_div_assoc]

lemma ramp_bound (h : 0 ≤ H) (l : ∀ s ∈ uIcc a t, ‖U s‖ ≤ H*|s-a|) :
    ‖∫ s in a..t, U s‖ ≤ H*|t-a|^2/2 := by
  refine le_trans ?_ (ramp h a t).le
  apply intervalIntegral.norm_integral_le_abs_of_norm_le
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    exact l s (uIoc_subset_uIcc hs)
  exact (continuous_const.mul (continuous_id.sub continuous_const).abs).intervalIntegrable _ _

theorem cubic (hn : 0 ≤ H) (hs : H*|b-a|^2 ≤ 1/4)
    (hy : ContinuousOn Y (uIcc a b)) (hu : ContinuousOn U (uIcc a b))
    (pos : ∀ t ∈ uIcc a b, Y t = ∫ s in a..t, U s)
    (vel : ∀ t ∈ uIcc a b, U t - v = ∫ s in a..t, g s)
    (bound : ∀ᵐ t ∂volume.restrict (uIcc a b), ‖g t‖ ≤ H * ‖Y t‖) :
    ‖Y b - (b-a) • v‖ ≤ H * |b-a|^3 * ‖v‖ := by
  obtain ⟨m,hm,top⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hy.norm
  let M := ‖Y m‖
  have nn : 0 ≤ M := norm_nonneg _
  have acc (t : ℝ) (ht : t ∈ uIcc a b) : ‖U t - v‖ ≤ H*M*|t-a| := by
    rw [vel t ht]
    have g₀ := ae_restrict_of_ae_restrict_of_subset (uIoc_subset_uIcc.trans
      (uIcc_subset_uIcc_left ht)) bound
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mp g₀] with s e h
    exact (e h).trans (mul_le_mul_of_nonneg_left (top (uIcc_subset_uIcc_left ht
      (uIoc_subset_uIcc h))) hn)
  have dev (t) (ht : t ∈ uIcc a b) :
      ‖Y t - (t-a) • v‖ ≤ (H*|b-a|^2/2)*M := by
    have hi := (hu.mono (uIcc_subset_uIcc_left ht)).intervalIntegrable (μ:=volume)
    rw [pos t ht,←intervalIntegral.integral_const,←intervalIntegral.integral_sub hi
      intervalIntegrable_const]
    apply (ramp_bound (mul_nonneg hn nn)
      (fun s h => acc s (uIcc_subset_uIcc_left ht h))).trans
    have k := pow_le_pow_left₀ (abs_nonneg _) (Local.length_le ht) 2
    linarith only [mul_le_mul_of_nonneg_left k (mul_nonneg hn nn)]
  have b₀ : M ≤ |b-a| *‖v‖ + (H*|b-a|^2/2)*M := by
    have j := norm_sub_norm_le (Y m) ((m-a) • v)
    rw [norm_smul,Real.norm_eq_abs] at j
    change M - |m-a| *‖v‖ ≤ _ at j
    linarith [dev m hm,mul_le_mul_of_nonneg_right (Local.length_le hm) (norm_nonneg v)]
  have k : (1+H*|b-a|^2)*(H*|b-a|^2/2) ≤ H*|b-a|^2 := by
    have q : 0 ≤ H*|b-a|^2 := by positivity
    nlinarith only [hs,q]
  exact (Local.algebra (by positivity) nn k b₀ (dev b right_mem_uIcc)).trans_eq (by ring)

end
end CoulombR12.FlightDetails
