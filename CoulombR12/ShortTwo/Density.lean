import CoulombR12.ShortTwo.Hits

/-! Both fixed-time alternatives for a single volume element, based on ATG DoubleDensity and DoubleNear. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ShortTwo
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles TreeVolume TwoChords Lag
open scoped Interval RealInnerProductSpace
variable {B : ExtendedBackground} {L : RoughSpatialField}
    {s t a b c p q r d g h w C R K T N M Q W : ℝ} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint} {f : ℝ → ℝ → PhasePoint → ℝ≥0∞}
    {p' q' t' : ℝ} {L₀ : ℝ≥0∞} {m σ τ ξ δ β γ : ℝ} {E : Set PhasePoint}
    {x₀ v₀ : R3} {A : FlowData a T}
variable (vol : Preserves B L) (localJ : Short L J)

variable (cp : 0 < C) (hp : 0 < p) (hp' : 0 < p') (hr : 0 < r)
    (hq : 0 < q) (hq' : 0 < q') (hs : 0 < σ) (hb : 0 < b)
    (hit : PairHit B L E X Z C p p' r t t')
    (mt : t ∈ Kick.span B) (mt' : t' ∈ Kick.span B) (lag : |t-t'| ≤ Local.localTime L.lip)

include cp hp hp' hr hit mt mt' lag vol in
lemma fixed_density (me : MeasurableSet E) :
    volume E ≤ ENNReal.ofReal
      (volumeFactor C * (p^3*p'^3) * ((max r |t-t'|)^3)⁻¹) := by
  rcases le_total |t-t'| r with u|u
  · rw [max_eq_left u]
    rcases hit.thin with ⟨v,vp,vs,w,h⟩|⟨v,vp,vs,w,h⟩
    · exact (ShortTwo.velocity_hit vol (by positivity) (by positivity) hit.left h).trans
        (ENNReal.ofReal_le_ofReal (velocity_cost cp hp hp' hr vp vs))
    rw [mul_comm (p^3)]
    exact (ShortTwo.velocity_hit vol (by positivity) (by positivity) hit.right h).trans
      (ENNReal.ofReal_le_ofReal (velocity_cost cp hp' hp hr vp vs))
  have h := hr.trans_le u
  rw [max_eq_right u]
  refine (ShortTwo.double_hit vol mt' mt h lag (mul_pos cp hp').le (mul_pos cp hp).le me
    hit.right hit.left).trans_eq ?_
  unfold content volumeFactor
  congr 1
  rw [div_pow,div_eq_mul_inv];ring

include cp hp hp' hr hq hq' hs mt mt' lag vol in
lemma pair_density {F : PhasePoint → ℝ≥0∞} (mF : Measurable F)
    (z : PairBound B L X Z C p q p' q' r σ t t' F) :
    ∫⁻ y, F y ≤ ENNReal.ofReal (kernelFactor C/(q*q')) *
      ENNReal.ofReal (((r+difference X Z t/σ+|t-t'|)^3)⁻¹) := by
  let S := {y | F y ≠ 0}
  have m : MeasurableSet S := (measurableSet_eq_fun mF measurable_const).compl
  by_cases ex : S.Nonempty
  · have loc := z.near ex.choose ex.choose_spec
    have cover : ∀ y, F y ≤ S.indicator (fun _ => ENNReal.ofReal (weightPair p q p' q')) y := by
      intro y
      by_cases a : y ∈ S
      · rw [indicator_of_mem a];exact z.size y
      rw [show F y = 0 from not_ne_iff.mp a];exact bot_le
    refine (lintegral_mono cover).trans ?_
    rw [lintegral_indicator m,setLIntegral_const]
    refine (mul_le_mul' le_rfl (ShortTwo.fixed_density vol cp hp hp' hr z.links mt mt' lag m)).trans ?_
    rw [←ENNReal.ofReal_mul (wp_nonneg hp hq hp' hq'),
      ←ENNReal.ofReal_mul (div_nonneg (kn cp) (by positivity))]
    exact ENNReal.ofReal_le_ofReal
      (absorb_distance cp hp hp' hr hq hq' hs (differ_nn ..) (abs_nonneg _) loc)
  have h : F = 0 := funext (fun y => not_ne_iff.mp (fun m => ex ⟨y,m⟩))
  simp [h]


end
end CoulombR12.ShortTwo
