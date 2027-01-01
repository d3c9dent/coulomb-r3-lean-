import CoulombR12.IsolatedDate.Theorem
import CoulombR12.DensityDetails.Tail

/-! Exact integral of the inverse cube above a positive floor, with integrability at both ends. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IsolatedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open IsolatedDate
open ShortFlow (Sizes)
open Returns (Threshold Weights returnCondition)
variable {a T s t r d L C M p q D Q u v H E J B A b η R : ℝ} {m : ℕ}
  {F : FlowData a T} {K : Set PhasePoint} {W : Weights}
  {V : Type} [Fintype V] [DecidableEq V] {P U : V → ℝ}
set_option linter.unusedSectionVars false

theorem ray (bp : 0 < b) :
    IntegrableOn (fun r : ℝ => ((max b r)^3)⁻¹) (Ioi 0) ∧
    (∫ r : ℝ in Ioi 0, ((max b r)^3)⁻¹) = 3/(2*b^2) := by
  let f := fun r : ℝ => ((max b r)^3)⁻¹
  have low : EqOn f (fun _ => (b^3)⁻¹) (Ioc 0 b) :=
    fun t h => by unfold f;rw [max_eq_left h.2]
  have high : EqOn f (fun r => r^(-3:ℝ)) (Ioi b) := by
    intro t h
    have p : b < t := h
    dsimp only [f]
    rw [max_eq_right p.le,Real.rpow_neg (bp.trans p).le,
      show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have l : IntegrableOn f (Ioc 0 b) := (integrableOn_const (C:=(b^3)⁻¹) measure_Ioc_lt_top.ne).congr_fun low.symm measurableSet_Ioc
  have u : IntegrableOn f (Ioi b) := (integrableOn_Ioi_rpow_of_lt
    (by norm_num : (-3:ℝ) < -1) bp).congr_fun high.symm measurableSet_Ioi
  rw [←Ioc_union_Ioi_eq_Ioi bp.le]
  refine ⟨l.union u,?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi l u,
    setIntegral_congr_fun measurableSet_Ioc low,setIntegral_congr_fun measurableSet_Ioi high,
    setIntegral_const,Real.volume_real_Ioc_of_le bp.le,sub_zero,smul_eq_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) bp,
    show (-3+1:ℝ) = -2 by norm_num,Real.rpow_neg bp.le,
    show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  push_cast
  field_simp
  ring

end
end CoulombR12.IsolatedDetails
