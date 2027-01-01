import CoulombR12.EncounterMoment.Product

/-! The two positive-time terms of the moment: the averaged term costs one block count, the singular term a dyadic shell sum. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.EncounterMoment
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace
variable {k : ℕ} {P : TestGroup k} {i j : Fin k}
  {s b a T A r q C N d L : ℝ}
set_option synthInstance.maxSize 8192

def price (P : TestGroup k) (i j : Fin k) (t : ℝ) :=
  (1+|Real.log (P.qScale i j t)|)^2 * (P.qScale i j t/P.r i j t)

lemma rate (ij : P.sim i j) (ht : s ∈ Icc 0 P.t₁) (tp : 0 < T) :
    integrand P i j T s ≤ (blockLen T P.N)⁻¹ / P.N + price P i j s / P.N := by
  have rp := positive_r ij s ht
  have qp := positive_q ij s ht
  have np := P.hN
  have lp := blockLen_pos tp P.hN3
  have hi : P.qScale i j s ≤ 1 := min_le_left ..
  unfold integrand GroupSystem.pulseWeightDensity price
  rw [add_mul]
  apply add_le_add
  · have e : P.qScale i j s^2 ≤ 1 := pow_le_one₀ qp.le hi
    field_simp
    exact e
  apply le_of_eq
  field_simp
  exact mul_div_cancel_right₀ _ qp.ne'

theorem estimate (ij : P.sim i j) (tp : 0 < T) (st : P.t₁ ≤ T)
    (bound : (∫ t in P.J, price P i j t) ≤ C * Real.log P.N ^ 4) :
    (∫ t in Icc 0 P.t₁, integrand P i j T t) ≤
      (blockCount P.N : ℝ)/P.N + C * Real.log P.N ^ 4 / P.N := by
  have rp := positive_r ij
  have qp := positive_q ij
  have np := P.hN
  have lp := blockLen_pos tp P.hN3
  have cp : ContinuousOn (price P i j) (Icc 0 P.t₁) :=
    ((continuousOn_const.add ((scale_cont ij).log (fun t h => (qp t h).ne')).abs).pow 2).mul
      ((scale_cont ij).div (radius_cont P i j) (fun t h => (rp t h).ne'))
  have ci : ContinuousOn (integrand P i j T) (Icc 0 P.t₁) :=
    (P.pulseWeightDensity_continuousOn i j P.ht₀ ij rp T).mul
      (((radius_cont P i j).mul (scale_cont ij)).pow 2)
  have h : IntegrableOn (fun _ : ℝ => (blockLen T P.N)⁻¹ / P.N) (Icc 0 P.t₁) :=
    continuousOn_const.integrableOn_Icc
  have z := (cp.integrableOn_Icc (μ:=volume)).div_const P.N
  refine (setIntegral_mono_on ci.integrableOn_Icc (h.add z) measurableSet_Icc
    (fun _ ht => rate ij ht tp)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h z,setIntegral_const,smul_eq_mul,integral_div]
  apply add_le_add
  · rw [Real.volume_real_Icc,sub_zero,max_eq_left (duration P)]
    apply le_trans (mul_le_mul_of_nonneg_right st (by positivity))
    have := blockCount_pos P.hN3
    unfold blockLen
    field_simp
    exact le_rfl
  rw [dates] at bound
  exact div_le_div_of_nonneg_right bound np.le

end
end CoulombR12.EncounterMoment
