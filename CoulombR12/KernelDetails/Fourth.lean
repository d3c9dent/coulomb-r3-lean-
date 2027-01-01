import CoulombR12.KernelDetails.Profile

/-! The fourth-power kernel tested at a second time against Hₜ, using both parts of the one-function estimate. -/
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

open IntervalBackground (unitBallVolumeR3_pos)
variable (B : IntervalBackground)

def bound (B : IntervalBackground) (C : ℝ) :=
  max (mass B C) (density B C * (17 * unitBallVolumeR3))

def tilted (B : IntervalBackground) (C p q : ℝ) (X V : ℝ → R3) (t : ℝ) :=
  (phaseDensity (B.f 0)).withDensity (H B C p q X V t)

def proximity (B : IntervalBackground) (lam : ℝ) (Z : ℝ → R3) (z : PhasePoint) (s : ℝ) :=
  BIntegrand lam (fun u => (B.Ψ 0 u z).1) Z s

lemma prox_meas (m : Measurable Z) (lam : ℝ) : Measurable (uncurry (proximity B lam Z)) := by
  have x : Measurable (fun w : PhasePoint × ℝ => (B.Ψ 0 w.2 w.1).1) :=
    measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
  exact ENNReal.measurable_ofReal.comp
    ((measurable_const.add (x.sub (m.comp measurable_snd)).norm).pow_const 2).inv

lemma bound_nn (C : ℝ) : 0 ≤ bound B C := by
  have h := B.hCf
  unfold bound
  exact le_max_of_le_left (by unfold mass; positivity)

theorem fourth (ht : t ∈ Icc (-B.Tbar) B.T) (hu : t' ∈ Icc (-B.Tbar) B.T)
    (ne : t ≠ t') (short : |t'-t| ≤ Local.localTime B.L0) (cp : 0 < C)
    (pp : 0 < p) (qp : 0 < q) (lp : 0 < lam) (X V Z : ℝ → R3) :
    ∫⁻ z, proximity B lam Z z t' ^ 2 ∂tilted B C p q X V t ≤
      ENNReal.ofReal (bound B C * (piece lam q |t-t'|)^2) := by
  let F (x : R3) := ENNReal.ofReal (((lam + ‖x - Z t'‖)^4)⁻¹)
  have m : Measurable F := by unfold F;fun_prop
  have h (x : R3) : F x ≤ ENNReal.ofReal ((lam^4)⁻¹) := by
    unfold F
    gcongr
    exact le_add_of_nonneg_right (norm_nonneg _)
  have e (z : PhasePoint) : proximity B lam Z z t' ^ 2 = F (B.Ψ 0 t' z).1 := by
    unfold proximity BIntegrand F
    rw [sq,← ENNReal.ofReal_mul (by positivity),← mul_inv,← pow_add]
  simp_rw [e]
  have mm : Measurable (fun z => F (B.Ψ 0 t' z).1) :=
    m.comp (measurable_fst.comp (B.hΨ_meas 0 t'))
  rw [tilted,lintegral_withDensity_eq_lintegral_mul _ (meas B _ _ _ _ _ _) mm]
  have cf := B.hCf
  have unit := unitBallVolumeR3_pos
  have dp := abs_pos.mpr (sub_ne_zero.mpr ne)
  refine (single B ht hu ne short cp pp qp X V F m h).trans ?_
  unfold piece
  rcases le_total (q/lam^2) ((Real.sqrt (q*lam) * (|t-t'| * Real.sqrt |t-t'|))⁻¹) with i|i
  · rw [min_eq_left i]
    refine le_trans (min_le_left ..) ?_
    rw [←ENNReal.ofReal_mul (by unfold mass;positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact le_trans (b:=mass B C * (q/lam^2)^2) (by apply le_of_eq;field_simp)
      (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
  rw [min_eq_right i]
  refine (min_le_right ..).trans ((mul_le_mul (le_refl _)
    (lintegral_inv_add_norm_pow_four_le lp (Z t')) zero_le zero_le).trans ?_)
  rw [←ENNReal.ofReal_mul (by unfold density;positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
  rw [inv_pow,mul_pow,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt dp.le]
  apply le_of_eq
  field_simp

end
end CoulombR12.KernelDetails
