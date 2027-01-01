import CoulombR12.EndpointKernel.Volume
import CoulombR12.EndpointKernel.Smooth

/-! The endpoint estimate in terms of the minimum speed and N. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.EndpointKernel
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {k m : ℕ} {q C b l : ℝ}

/-- Both inequalities of eq:BXZ. The minimizing time is chosen
before the parameters of the kernel, on the whole interaction interval. -/
theorem bxz (k₀ : ℕ) (L G C₀ E : ℝ) (ln : 0 ≤ L) (gn : 0 ≤ G)
    (cp : 0 < C₀) (en : 0 ≤ E) :
    ∃ A : ℝ, 0 < A ∧ ∀ k ≤ k₀, ∀ P : TestGroup k,
      P.L₀ = L → P.G = G → P.C₀ = C₀ → P.Emax = E →
      ∀ i j, P.sim i j → ∃ a ∈ P.J,
        IsMinOn (P.qScale i j) P.J a ∧
        P.N^(-(1/3:ℝ)) ≤ P.qScale i j a ∧
        ∀ b l : ℝ, 0 < b → 0 < l →
        BTest P.J b l (P.x i) (P.x j) ≤ ENNReal.ofReal (A/(b*P.qScale i j a)) ∧
        A/(b*P.qScale i j a) ≤ A*P.N^(1/3:ℝ)/b := by
  obtain ⟨C,c,h⟩ := close_volume k₀ L G C₀ E ln gn cp en
  refine ⟨4*C,by positivity,?_⟩
  intro k hk P u v w x i j z
  obtain ⟨t,ht,m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr P.ht) (P.qScale_continuousOn z)
  have p := P.qScale_pos z ht
  have s := P.qScale_ge_N_neg_third z ht
  refine ⟨t,ht,m,s,?_⟩
  intro b l bp lp
  have d (r : ℝ) (_ : 0 < r) : MeasurableSet {a | a ∈ P.J ∧ P.r i j a ≤ r} := by
    have e : ContinuousOn (P.r i j) P.J := ((P.hx_cont i).sub (P.hx_cont j)).norm
    have y := e.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := r))
    exact y.measurableSet
  have f (r : ℝ) (rp : 0 < r) :
      volume {a | a ∈ P.J ∧ P.r i j a ≤ r} ≤ ENNReal.ofReal (C*(P.qScale i j t)⁻¹*r) := by
    rw [mul_right_comm C]
    exact h k hk P u v w x i j z _ p (P.qScale_le_one i j t) (fun _ a => m a) r rp
  constructor
  · have y := smooth (J := P.J) (r := P.r i j) measurableSet_Icc
      (fun a _ => norm_nonneg _) (by positivity : 0 ≤ C*(P.qScale i j t)⁻¹) lp d f
    unfold BTest
    refine (mul_le_mul_of_nonneg_left y (show 0 ≤ ENNReal.ofReal (l/b) by positivity)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have y := inv_anti₀ (Real.rpow_pos_of_pos P.hN _) s
  rw [Real.rpow_neg P.hN.le,inv_inv] at y
  exact le_trans (le_of_eq (show 4*C/(b*P.qScale i j t) = 4*C*(P.qScale i j t)⁻¹/b by field_simp))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left y (by positivity)) bp.le)

end
end CoulombR12.EndpointKernel
