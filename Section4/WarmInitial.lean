import CoulombR3.Section4.WarmBump
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Warm
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField InitialWindow Metric
open scoped RealInnerProductSpace InnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {A D : Scales} {u₀ v₀ p₀ q₀ x₀ y₀ z₀ : R3} {i j' : Fin 3}
  {g : PhasePoint → ℝ} {h : R3 → ℝ} {U : R3 ≃ₗᵢ[ℝ] R3}


def normalization (A D : Scales) := (∫ z, bump A D z)⁻¹

lemma constant_pos (ha : ∀ i, 0 < A i) (hd : ∀ i, 0 < D i) : 0 < normalization A D := by
  apply inv_pos.mpr
  apply (bump_smooth A D).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (bump_compact ha hd) (fun _ => expNegInvGlue.nonneg _) (x:=(0,0))
  exact ((bump_pos _ _ _).mpr (by simp [radiusSq])).ne'

lemma normalized_prob {g : PhasePoint → ℝ} (p : Integrable g volume)
    (n : ∀ z, 0 ≤ g z) (e : (∫ z, g z) = 1) :
    IsProbabilityMeasure (phaseDensity g) := by
  constructor
  rw [phaseDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal p (Eventually.of_forall n),e,ENNReal.ofReal_one]

def datum (ha : ∀ i, 0 < A i) (hd : ∀ i, 0 < D i) : Initial where
  p z := normalization A D * bump A D z
  compact := (bump_compact ha hd).mono (fun z hz k =>
    hz (show normalization A D * bump A D z = 0 by rw [show bump A D z = 0 from k,mul_zero]))
  smooth := contDiff_const.mul (bump_smooth A D)
  nn z := mul_nonneg (constant_pos ha hd).le (expNegInvGlue.nonneg _)
  prob := by
    refine normalized_prob (((bump_smooth A D).continuous.integrable_of_hasCompactSupport
      (bump_compact ha hd)).const_mul _) (fun _ => mul_nonneg
        (constant_pos ha hd).le (expNegInvGlue.nonneg _)) ?_
    rw [integral_const_mul,normalization]
    exact inv_mul_cancel₀ (inv_pos.mp (constant_pos ha hd)).ne'

lemma formula (ha : ∀ i, 0 < A i) (hd : ∀ i, 0 < D i) (x v : R3) :
    let r := ∑ i, ((x i)^2/(A i)^2 + (v i)^2/(D i)^2)
    (datum ha hd).p (x,v) = if r < 1 then
        normalization A D * Real.exp (-1 / (1-r)) else 0 := by
  have e : (∑ i, ((x i)^2/(A i)^2 + (v i)^2/(D i)^2)) = radiusSq A D (x,v) := by
    simp only [Finset.sum_add_distrib,radiusSq,quad]
  change normalization A D * expNegInvGlue (1-radiusSq A D (x,v)) = _
  dsimp only
  rw [e]
  split_ifs with h
  · rw [expNegInvGlue,ite_eq_right (not_le_of_gt (sub_pos.mpr h)),neg_div,one_div]
  · rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (not_lt.mp h)),mul_zero]

lemma glue_inj {u v : ℝ} (pu : 0 < u) (e : expNegInvGlue v = expNegInvGlue u) : v = u := by
  have pv : 0 < v := by
    by_contra! l
    rw [expNegInvGlue.zero_of_nonpos l] at e
    exact (expNegInvGlue.pos_of_pos pu).ne e
  rw [expNegInvGlue,expNegInvGlue,ite_eq_right pu.not_ge,ite_eq_right pv.not_ge] at e
  exact inv_injective (neg_injective (Real.exp_injective e))

lemma spatial_level (ha : ∀ i, 0 < A i) (hd : ∀ i, 0 < D i)
    (p : quad A x₀ < 1) (e : (datum ha hd).p (y₀,0) = (datum ha hd).p (x₀,0)) :
    quad A y₀ = quad A x₀ := by
  have g := mul_left_cancel₀ (constant_pos ha hd).ne' e
  change bump A D (y₀,0) = bump A D (x₀,0) at g
  simp only [bump,radiusSq,q_zero,add_zero] at g
  exact sub_right_injective (glue_inj (sub_pos.mpr p) g)

end
end CoulombR3.Section4.Warm
