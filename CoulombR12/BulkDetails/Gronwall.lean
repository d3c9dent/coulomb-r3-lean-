import CoulombR12.BulkDetails.Before
import CoulombR3.Section1.FirstMoment

/-! Gronwall at each fixed end time, using monotonicity of both the forcing envelope and the internal impulses. The exact factor is exp(L₀ T). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.BulkDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem n}
    {R s t a b C D γ β A : ℝ} {i j : Fin n}
    {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}

variable {U : Finset (Fin n)}

theorem gronwall (p : IsPhysicalSystem B S ω s P) (hi : i ∉ U)
    (np : 1 < n) (ht : t ∈ Icc 0 s) (cp : 0 ≤ C)
    (rem : ∀ a ∈ Icc 0 t, ‖bulkRemainderIntegral B P i U a‖ ≤
      C*probeLog n*Real.sqrt (probeH n)*bulkRho n γ a) :
    distance P S ω i t ≤ Real.exp (B.L0*B.T) *
      (C*probeLog n*Real.sqrt (probeH n)*probeH n*bulkRho n γ t + impulse P i U t) := by
  let M := C*probeLog n*Real.sqrt (probeH n)*probeH n
  let L := M*bulkRho n γ t + impulse P i U t
  have mp : 0 ≤ M := by
    have l := probeLog_pos np
    have h := probeH_pos np
    unfold M
    positivity
  have a : 0 ≤ L := add_nonneg (mul_nonneg mp (bulkRho_nonneg (by omega)))
    (Finset.sum_nonneg fun j _ => P.I_int_nonneg i j _)
  have c := (distance_c p i).mono (Icc_subset_Icc_right ht.2)
  obtain ⟨K,k⟩ := (isCompact_Icc.image_of_continuousOn c).bddAbove
  have w : ∃ M', 0 ≤ M' ∧ ∀ u ∈ Icc 0 t, distance P S ω i u ≤ M' :=
    ⟨max 0 K,le_max_left ..,fun u hu => (k (mem_image_of_mem _ hu)).trans (le_max_right ..)⟩
  have z := integral_gronwall ht.1 a (w:=fun _ => B.L0) intervalIntegrable_const
    (fun _ _ => B.hL0) w ((c.intervalIntegrable_of_Icc ht.1).const_mul B.L0)
  have y : ∀ u ∈ Icc 0 t, distance P S ω i u ≤
      L + ∫ v in (0:ℝ)..u, B.L0*distance P S ω i v := by
    intro u hu
    have l := on_prefix p hi np ⟨hu.1,hu.2.trans ht.2⟩ cp
      (fun x h => rem x (Icc_subset_Icc_right hu.2 h))
    have b := mul_le_mul_of_nonneg_left (bulkRho_le_of_le (γ:=γ) np hu.2) mp
    have d := increasing p hi ht.1 ht.2 u hu.2
    rw [intervalIntegral.integral_const_mul]
    change distance P S ω i u ≤ B.L0 * (∫ v in (0:ℝ)..u, distance P S ω i v) +
      impulse P i U u + M * bulkRho n γ u at l
    unfold L
    linarith
  have r := z y t (right_mem_Icc.mpr ht.1)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm t,mul_comm L] at r
  exact r.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (ht.2.trans p.2.1) B.hL0)) a)

end
end CoulombR12.BulkDetails
