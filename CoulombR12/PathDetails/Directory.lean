import CoulombR12.Fan.Tuples

/-! Expectation, first moment bound and directory union with arbitrary admissible tuple length. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Fan
variable {N K c s p Q τ a b L R C A B D d x y z : ℝ}
set_option synthInstance.maxSize 8192

open ProbabilityTheory

lemma price {m : ℕ} (hN : 1 ≤ N) :
    (N ^ (-η / 6)) ^ m = N ^ (-(m:ℝ)*η/6) := by
  rw [←Real.rpow_natCast,←Real.rpow_mul (zero_le_one.trans hN)]
  congr 1
  ring

theorem directory (C4 : ℝ) (m : ℕ) (hm : 6*(C4+2)/η < m)
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ} (hN : 1 ≤ N)
    (hcard : (Fintype.card ι : ℝ) ≤ N ^ C4)
    (tupleCount : ι → Ω → ℝ)
    (hnn : ∀ i ω, 0 ≤ tupleCount i ω)
    (hint : ∀ i, Integrable (tupleCount i) P)
    (hE : ∀ i, ∫ ω, tupleCount i ω ∂P ≤ (N ^ (-η/6)) ^ m) :
    (∀ i, ∫ ω, tupleCount i ω ∂P ≤ N ^ (-(m:ℝ)*η/6)) ∧
    P.real {ω | ∃ i : ι, 1 ≤ tupleCount i ω} ≤ N ^ C4 * N ^ (-(m:ℝ)*η/6) ∧
    N ^ C4 * N ^ (-(m:ℝ)*η/6) ≤ N ^ (-(2:ℝ)) := by
  have eq := price (m := m) hN
  refine ⟨fun i => (hE i).trans_eq eq, ?_, ?_⟩
  swap
  · rw [←Real.rpow_add (zero_lt_one.trans_le hN)]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [(div_lt_iff₀ η_pos).mp hm])
  rw [←eq]
  have t (i : ι) : P.real {ω | 1 ≤ tupleCount i ω} ≤ (N ^ (-η/6)) ^ m := by
    simpa using (mul_meas_ge_le_integral_of_nonneg (ae_of_all P (hnn i)) (hint i) (1:ℝ)).trans (hE i)
  rw [show {ω | ∃ i : ι, 1 ≤ tupleCount i ω} = ⋃ i, {ω | 1 ≤ tupleCount i ω}
    by ext; simp]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (fun i _ => t i)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (pow_nonneg (Real.rpow_nonneg
    (zero_le_one.trans hN) _) _)

end
end CoulombR12.PathDetails
