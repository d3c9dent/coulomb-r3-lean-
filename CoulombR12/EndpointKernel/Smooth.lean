import CoulombR3.Section2.Kernels

/-! Dyadic integration of the reciprocal-square proximity kernel. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.EndpointKernel
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {k m : ℕ} {q C b l : ℝ}

/-- A distribution bound at all positive radii implies the smoothed
kernel bound. The dyadic split uses λ + r rather than r, so a separate
inner shell is unnecessary. -/
theorem smooth {J : Set ℝ} {r : ℝ → ℝ} (m : MeasurableSet J)
    (v : ∀ t ∈ J, 0 ≤ r t) (cn : 0 ≤ C) (lp : 0 < l)
    (e : ∀ p : ℝ, 0 < p → MeasurableSet {t | t ∈ J ∧ r t ≤ p})
    (h : ∀ p : ℝ, 0 < p → volume {t | t ∈ J ∧ r t ≤ p} ≤ ENNReal.ofReal (C*p)) :
    (∫⁻ t in J, ENNReal.ofReal (((l+r t)^2)⁻¹)) ≤ ENNReal.ofReal (4*C/l) := by
  let x := fun n : ℕ => (2:ℝ)^n*l
  let E := fun n : ℕ => {t | t ∈ J ∧ r t ≤ 2*x n}
  let U := fun (n : ℕ) => (E n).indicator (fun _ => ENNReal.ofReal (((x n)^2)⁻¹))
  have xp (n : ℕ) : 0 < x n := by unfold x; positivity
  have em (n : ℕ) : MeasurableSet (E n) := e _ (by positivity [xp n])
  have cmp : ∀ᵐ t ∂volume.restrict J,
      ENNReal.ofReal (((l+r t)^2)⁻¹) ≤ ∑' n : ℕ, U n t := by
    filter_upwards [ae_restrict_mem m] with t ht
    obtain ⟨n,a,d⟩ := exists_nat_pow_near
      ((one_le_div lp).mpr (le_add_of_nonneg_right (v t ht))) (by norm_num : (1:ℝ)<2)
    have u : x n ≤ l+r t := (le_div_iff₀ lp).mp a
    have i : t ∈ E n := by
      have q := (div_lt_iff₀ lp).mp d
      rw [pow_succ',mul_assoc] at q
      exact ⟨ht,(le_add_of_nonneg_left lp.le).trans q.le⟩
    refine le_trans ?_ (le_tsum _ n)
    rw [show U n t = ENNReal.ofReal (((x n)^2)⁻¹) from indicator_of_mem i _]
    exact ENNReal.ofReal_le_ofReal
      (inv_anti₀ (pow_pos (xp n) 2) (pow_le_pow_left₀ (xp n).le u 2))
  have one (n : ℕ) : (∫⁻ t in J, U n t) ≤ ENNReal.ofReal (2*C/l*(1/2:ℝ)^n) := by
    unfold U
    rw [lintegral_indicator_const (em n)]
    have a : E n ⊆ J := fun _ h => h.1
    rw [Measure.restrict_apply (em n),inter_eq_self_of_subset_left a]
    refine (mul_le_mul_of_nonneg_left (h (2*x n) (by positivity [xp n])) (by positivity) :
        ENNReal.ofReal (((x n)^2)⁻¹) * volume (E n) ≤ _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 1
    rw [one_div,inv_pow]
    unfold x
    field_simp
  have S := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine (lintegral_mono_ae cmp).trans ?_
  rw [lintegral_tsum (f := U) (fun n => (measurable_const.indicator (em n)).aemeasurable)]
  refine (tsum_le_tsum one).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (S.mul_left (2*C/l)),
    tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  congr 1
  ring

end
end CoulombR12.EndpointKernel
