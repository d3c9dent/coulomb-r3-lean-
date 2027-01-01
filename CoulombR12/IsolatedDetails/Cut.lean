import CoulombR12.IsolatedDetails.Ray

/-! Both signed copies of the relative time. The leading integral has exactly the value 3/2, with the same factor for the endpoint correction. -/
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

lemma clip (qp : 0 < Q) (rp : 0 < r) :
    min (Q^2*(r^3)⁻¹) Q⁻¹ = Q^2*((max Q r)^3)⁻¹ := by
  have e : Q⁻¹ = Q^2*(Q^3)⁻¹ := by field_simp
  rw [e]
  rcases le_total Q r with h|h
  · rw [max_eq_right h,min_eq_left (mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos qp 3) (pow_le_pow_left₀ qp.le h 3)) (sq_nonneg Q))]
  rw [max_eq_left h,min_eq_right (mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos rp 3) (pow_le_pow_left₀ rp.le h 3)) (sq_nonneg Q))]

theorem main (qp : 0 < Q) :
    IntegrableOn (fun r : ℝ => min (Q^2*(r^3)⁻¹) Q⁻¹) (Ioi 0) ∧
    (∫ r : ℝ in Ioi 0, min (Q^2*(r^3)⁻¹) Q⁻¹) = 3/2 := by
  have e : EqOn (fun r : ℝ => min (Q^2*(r^3)⁻¹) Q⁻¹)
      (fun r => Q^2*((max Q r)^3)⁻¹) (Ioi 0) := fun _ hr => clip qp hr
  obtain ⟨i,b⟩ := ray qp
  refine ⟨IntegrableOn.congr_fun (i.const_mul (Q^2)) e.symm measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e,integral_const_mul,b]
  field_simp

theorem price (qp : 0 < Q) (bp : 0 < b) (u : ℝ) (A : ℝ) :
    2/u * (∫ r : ℝ in Ioi 0, min (Q^2*(r^3)⁻¹) Q⁻¹) = 3/u ∧
    2/u * (∫ r : ℝ in Ioi 0, min (Q^2*(r^3)⁻¹) Q⁻¹ + (A^3/Q)*((max b r)^3)⁻¹) =
      3/u*(1+A^3/(Q*b^2)) := by
  obtain ⟨i,z⟩ := main qp
  obtain ⟨l,e⟩ := ray bp
  rw [integral_add i (l.const_mul (A^3/Q)),integral_const_mul,z,e]
  constructor <;> ring

end
end CoulombR12.IsolatedDetails
