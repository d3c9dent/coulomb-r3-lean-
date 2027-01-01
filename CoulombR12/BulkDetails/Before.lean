import CoulombR12.BulkDetails.Discrepancy

/-! The pre-Gronwall inequality for position errors along exact trajectories and their independent characteristics. -/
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

/-- Integrate up to t using a bound on the primitive of the forces from U.
Both the Lipschitz coefficient and the integral of ρ retain their manuscript constants. -/
theorem before (p : IsPhysicalSystem B S ω s P) (hi : i ∉ U)
    (np : 1 < n) (ht : t ∈ Icc 0 s) (cp : 0 ≤ C) (dp : 0 ≤ D)
    (rem : ∀ a ∈ Icc 0 t, ‖bulkRemainderIntegral B P i U a‖ ≤ C*bulkRho n γ a)
    (inside : ∀ a ∈ Icc 0 t,
      ‖∫ u in (0:ℝ)..a, ∑ j ∈ U, bulkPairForce P i j u‖ ≤ D) :
    distance P S ω i t ≤ B.L0 * (∫ u in (0:ℝ)..t, distance P S ω i u) +
      D + C * probeH n * bulkRho n γ t := by
  let Z := distance P S ω i
  let F := B.L0 * (∫ u in (0:ℝ)..t, Z u) + D
  have fn : 0 ≤ F := add_nonneg (mul_nonneg B.hL0
    (intervalIntegral.integral_nonneg ht.1 fun _ _ => norm_nonneg _)) dp
  have b (u) (h : u ∈ Icc 0 t) : ‖P.v i u-S.U i u ω‖ ≤ F + C * bulkRho n γ u := by
    rw [physical_v_sub_background_eq p i U hi h.1 (h.2.trans ht.2)]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add (rem _ h) (inside _ h))) (field p i ht u h)).trans_eq ?_)
    dsimp [F,Z]
    ring
  have st := ((isPhysical_facts p).2.1.trans B.hT_le_one)
  have iv : IntervalIntegrable (fun u => ‖P.v i u-S.U i u ω‖) volume 0 t :=
    (intervalIntegrable_physical_v_sub_background p i).norm.mono_set
      (by rw [uIcc_of_le ht.1,uIcc_of_le p.1]; exact Icc_subset_Icc_right ht.2)
  have jr : IntervalIntegrable (fun u => C*bulkRho n γ u) volume 0 t :=
    ((continuous_bulkRho n γ).intervalIntegrable _ _).const_mul _
  have l := intervalIntegral.integral_mono_on ht.1 iv
    ((intervalIntegrable_const (c:=F)).add jr) b
  rw [intervalIntegral.integral_add intervalIntegrable_const jr,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,intervalIntegral.integral_const_mul] at l
  unfold distance
  rw [physical_x_sub_background_eq p i ht.1 ht.2]
  refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans (l.trans ?_)
  rw [mul_assoc C]
  exact add_le_add (mul_le_of_le_one_left fn (ht.2.trans st))
    (mul_le_mul_of_nonneg_left (integral_bulkRho_le np ht.1) cp)

theorem on_prefix (p : IsPhysicalSystem B S ω s P) (hi : i ∉ U)
    (np : 1 < n) (ht : t ∈ Icc 0 s) (cp : 0 ≤ C)
    (rem : ∀ a ∈ Icc 0 t, ‖bulkRemainderIntegral B P i U a‖ ≤
      C*probeLog n*Real.sqrt (probeH n)*bulkRho n γ a) :
    ‖P.x i t - S.Y i t ω‖ ≤ B.L0 * (∫ u in (0:ℝ)..t, ‖P.x i u - S.Y i u ω‖) +
      (∑ j ∈ U, P.I_int i j (Icc 0 t)) +
      C*probeLog n*Real.sqrt (probeH n)*probeH n*bulkRho n γ t := by
  have a := probeLog_pos np
  have u : 0 ≤ impulse P i U t := Finset.sum_nonneg fun j _ => P.I_int_nonneg i j _
  refine before p hi np ht (by positivity) u rem ?_
  exact fun w hw => (norm_integral_bulkPairForce_sum_le p i U hi hw.1 (hw.2.trans ht.2)).trans
    (increasing p hi ht.1 ht.2 w hw.2)

end
end CoulombR12.BulkDetails
