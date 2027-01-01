import CoulombR12.ArmsDetails.Long

/-! A volume estimate for a mixed step along an arm. Retain both the uniform cost, suitable even for a closed arm, and the radius-one kernel for fixed compact outer trajectories. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ArmsDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles TreeVolume TwoChords Lag
open ShortTwo (Short Preserves)
open scoped Interval RealInnerProductSpace
variable {B : ExtendedBackground} {L : RoughSpatialField}
    {s t a b c p q r d g h w C R K T N M Q u v : ℝ} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint} {p' q' t' : ℝ} {L₀ : ℝ≥0∞}
    {m σ τ ξ δ β γ μ : ℝ} {E : Set PhasePoint} {A : FlowData a T}
variable (vol : Preserves B L) (localJ : Short L J)

variable (mj : MeasurableSet J) (sub : J ⊆ Kick.span B)
    (cp : 0 < C) (bp : 0 < b) (pp : 0 < p) (qp : 0 < q) (qu : q ≤ 1)
    (mx : Measurable X) (my : Measurable Y) (mz : Measurable Z)

lemma root (bp : 0 < b) (k : 0 ≤ K) (v : ℝ≥0∞) :
    (ENNReal.ofReal (K/b^2)*v)^((1:ℝ)/2) * (ENNReal.ofReal K*v)^((1:ℝ)/2) =
      ENNReal.ofReal (K/b)*v := by
  rw [←ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),mul_mul_mul_comm,
    ←ENNReal.ofReal_mul (by positivity),show K/b^2*K = K/b*(K/b) by ring,
    ENNReal.ofReal_mul (by positivity),←mul_mul_mul_comm,
    ←pow_two,←ENNReal.rpow_natCast_mul]
  norm_num

include vol localJ mj sub cp bp pp qp qu mx my in
theorem mixed (a : 0 < δ) :
    (∫⁻ z, W J C p q X (path B L z) * peak J b δ (path B L z) Y) ≤
      ENNReal.ofReal (factor C/b)*volume J := by
  have g := cross (ν:=volume) (box_meas B L J C p q mx) (peak_meas B L J b δ my)
    (measurable_const (a:=(1:ℝ≥0∞)))
  simp only [one_pow,mul_one] at g
  have u : C_WB2 C / b^2 ≤ factor C / b^2 :=
    div_le_div_of_nonneg_right (le_max_right ..) (sq_nonneg _)
  refine g.trans ?_
  rw [←root bp (factor_nonneg C) (volume J)]
  exact mul_le_mul'
    (ENNReal.rpow_le_rpow ((square vol localJ mj sub cp bp pp qp mx my a).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal u) le_rfl)) (by norm_num))
    (ENNReal.rpow_le_rpow (leaf vol mj sub cp pp qp qu mx) (by norm_num))

lemma unit_price (bp : 0 < b) (k : 0 ≤ K) (d : ∀ t ∈ J, ‖(X t).1-(Y t).1‖ ≤ R)
    (mj : MeasurableSet J) :
    ENNReal.ofReal (K/b) * volume J ≤ ENNReal.ofReal (K*(1+R)^2) * peak J b 1 X Y := by
  rw [peak,BTest,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ←show (∫⁻ _ in J, ENNReal.ofReal (K/b)) = ENNReal.ofReal (K/b)*volume J by simp]
  refine setLIntegral_mono' mj fun t ht => ?_
  dsimp only [BIntegrand]
  rw [←ENNReal.ofReal_mul (by positivity : 0 ≤ 1/b),←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have c := pow_le_pow_left₀ (by positivity)
    (add_le_add_right (d t ht) 1) 2
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left c k]

include vol localJ mj sub cp bp pp qp qu mx my in
theorem mixed_one (a : 0 < δ) (d : ∀ t ∈ J, ‖(X t).1-(Y t).1‖ ≤ R) :
    (∫⁻ z, W J C p q X (path B L z) * peak J b δ (path B L z) Y) ≤
      ENNReal.ofReal (factor C*(1+R)^2)*peak J b 1 X Y :=
  (mixed vol localJ mj sub cp bp pp qp qu mx my a).trans
    (unit_price bp (factor_nonneg C) d mj)

end
end CoulombR12.ArmsDetails
