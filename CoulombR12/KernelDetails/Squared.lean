import CoulombR12.KernelDetails.Minkowski
import CoulombR12.KernelDetails.Fourth

/-! The pointwise-in-time square estimate in the proof of eq:WB2, with the printed smooth weight and no velocity assumptions on the other path. -/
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

variable (B : IntervalBackground)

theorem root (ht : t ∈ Icc (-B.Tbar) B.T) (hu : t' ∈ Icc (-B.Tbar) B.T)
    (ne : t ≠ t') (short : |t'-t| ≤ Local.localTime B.L0) (cp : 0 < C)
    (pp : 0 < p) (qp : 0 < q) (lp : 0 < lam) (X V Z : ℝ → R3) :
    (∫⁻ z, proximity B lam Z z t' ^ 2 ∂tilted B C p q X V t)^(1/2:ℝ) ≤
      ENNReal.ofReal (Real.sqrt (bound B C)) * ENNReal.ofReal (piece lam q |t-t'|) := by
  have n := bound_nn B C
  have k : 0 ≤ piece lam q |t-t'| := by unfold piece;positivity
  refine (ENNReal.rpow_le_rpow (fourth B ht hu ne short cp pp qp lp X V Z)
    (by norm_num : 0 ≤ (1/2:ℝ))).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),←Real.sqrt_eq_rpow,
    Real.sqrt_mul n,Real.sqrt_sq k,ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

theorem squared (m : MeasurableSet J) (dates : J ⊆ Icc (-B.Tbar) B.T) (short : B.Short J)
    (ht : t ∈ J) (cp : 0 < C) (pp : 0 < p) (qp : 0 < q) (lp : 0 < lam)
    (bp : 0 < b) (X V : ℝ → R3) (zmeas : Measurable Z) :
    let K := 3*Real.sqrt (bound B C)
    let total := ∫⁻ z, H B C p q X V t z *
      BTest J b lam (fun s => (B.Ψ 0 s z).1) Z ^ 2 ∂(phaseDensity (B.f 0))
    total^(1/2:ℝ) ≤ ENNReal.ofReal (K/b) * weight J t lam q ∧
      ENNReal.ofReal (K/b) * weight J t lam q ≤ ENNReal.ofReal (6*K/b) := by
  let μ := tilted B C p q X V t
  let G := proximity B lam Z
  have n : SFinite (phaseDensity (B.f 0)) := IntervalBackground.sFinite_phaseDensity _
  have nm : SFinite μ := by unfold μ tilted; infer_instance
  have j : Measurable (uncurry G) := prox_meas B zmeas lam
  have w := minkowski μ (volume.restrict J) G j
  have e : Measurable (fun z => BTest J b lam (fun s => (B.Ψ 0 s z).1) Z ^ 2) :=
    (measurable_const.mul (j.lintegral_prod_right' (ν:=volume.restrict J))).pow_const 2
  have h := control (t:=t) lp qp bp (Real.sqrt_nonneg (bound B C)) m
    (fun s i ne => root B (dates ht) (dates i) ne.symm (short _ ht _ i) cp pp qp lp X V Z)
  dsimp only
  constructor
  · have swap : (∫⁻ z, H B C p q X V t z *
        BTest J b lam (fun s => (B.Ψ 0 s z).1) Z ^ 2 ∂(phaseDensity (B.f 0))) =
        (∫⁻ z, (ENNReal.ofReal (lam/b) * ∫⁻ s in J, G z s)^2 ∂μ) :=
      (lintegral_withDensity_eq_lintegral_mul _ (meas B C p q X V t) e).symm
    rw [swap]
    simp_rw [mul_pow]
    have a : Measurable (fun z => (∫⁻ s in J, G z s)^2) := j.lintegral_prod_right'.pow_const 2
    rw [lintegral_const_mul _ a]
    refine (ENNReal.rpow_le_rpow (mul_le_mul (le_refl _) w zero_le zero_le) (by norm_num)).trans ?_
    rw [←mul_pow,← ENNReal.rpow_natCast_mul,show (↑(2:ℕ) * (1/2):ℝ) = 1 by norm_num,
      ENNReal.rpow_one]
    exact h
  refine (mul_le_mul (le_refl _) (weight_le lp qp J t) zero_le zero_le).trans_eq ?_
  rw [show (6:ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end
end CoulombR12.KernelDetails
