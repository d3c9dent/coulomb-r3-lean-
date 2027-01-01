import CoulombR12.KernelDetails.Single

/-! Each of the three unintegrated two-test bounds, before choosing the strongest one. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.KernelDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open ProbabilityTheory
variable {p q p' q' t t' C M R D d a b s c v r l lam A : ℝ}
  {X V Z U : ℝ → R3} {J : Set ℝ}
set_option synthInstance.maxSize 8192

open IntervalBackground (volume_closedBall_R3 unitBallVolumeR3_pos)
variable (B : IntervalBackground)

def large (B : IntervalBackground) (C : ℝ) :=
  max (mass B C) (density B C * (unitBallVolumeR3*C^3))

lemma cap (C p q t : ℝ) (X V : ℝ → R3) (z : PhasePoint) :
    H B C p q X V t z ≤ ENNReal.ofReal ((p^3*q)⁻¹) := by
  unfold H WIntegrand
  split_ifs <;> simp

lemma by_mass (ht : t ∈ Icc (-B.Tbar) B.T) (cp : 0 < C)
    (pp : 0 < p) (qp : 0 < q) (pp' : 0 < p') (qp' : 0 < q')
    (X V Z U : ℝ → R3) (t' : ℝ) :
    ∫⁻ z, H B C p q X V t z * H B C p' q' Z U t' z ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (large B C/(q*q')*(q/p')^3) := by
  have cf := B.hCf
  have u := unitBallVolumeR3_pos
  refine (bounded B ht cp pp qp X V (cap B C p' q' t' Z U)).trans ?_
  rw [←ENNReal.ofReal_mul (by unfold mass;positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (b:=mass B C/(q*q')*(q/p')^3) (by apply le_of_eq;field_simp) ?_
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_max_left ..) (by positivity)) (by positivity)

def proj (C p q : ℝ) (z : R3) : R3 → ℝ≥0∞ :=
  (closedBall z (C*p)).indicator (fun _ => ENNReal.ofReal ((p^3*q)⁻¹))

lemma integral_proj (cp : 0 < C) (pp : 0 < p) (qp : 0 < q) (z : R3) :
    (∫⁻ u, proj C p q z u) = ENNReal.ofReal (unitBallVolumeR3*C^3/q) := by
  unfold proj
  rw [lintegral_indicator measurableSet_closedBall,setLIntegral_const,
    volume_closedBall_R3 _ (by positivity),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

lemma by_density (ht : t ∈ Icc (-B.Tbar) B.T) (hu : t' ∈ Icc (-B.Tbar) B.T)
    (ne : t ≠ t') (short : |t'-t| ≤ Local.localTime B.L0) (cp : 0 < C)
    (pp : 0 < p) (qp : 0 < q) (pp' : 0 < p') (qp' : 0 < q')
    (X V Z U : ℝ → R3) :
    ∫⁻ z, H B C p q X V t z * H B C p' q' Z U t' z ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (large B C/(q*q')*(|t-t'|^3)⁻¹) := by
  have cf := B.hCf
  have u := unitBallVolumeR3_pos
  have dp := abs_pos.mpr (sub_ne_zero.mpr ne)
  have e (z : PhasePoint) : H B C p' q' Z U t' z ≤ proj C p' q' (Z t') (B.Ψ 0 t' z).1 := by
    unfold H WIntegrand
    split_ifs with i
    · have j : (B.Ψ 0 t' z).1 ∈ closedBall (Z t') (C*p') := by
        rw [mem_closedBall,dist_comm,dist_eq_norm]
        exact i.1
      rw [proj,Set.indicator_of_mem j]
    exact zero_le
  have m : Measurable (proj C p' q' (Z t')) := measurable_const.indicator measurableSet_closedBall
  refine (lintegral_mono fun z => mul_le_mul (le_refl (H B C p q X V t z))
    (e z) zero_le zero_le).trans ((B.WIntegrand_two_time_le ht hu ne short cp pp qp X V m).trans ?_)
  rw [integral_proj cp pp' qp',←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (b:=density B C*(unitBallVolumeR3*C^3)/(q*q')*(|t-t'|^3)⁻¹)
    (by unfold density;apply le_of_eq;field_simp) ?_
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_max_right ..) (by positivity)) (by positivity)

end
end CoulombR12.KernelDetails
