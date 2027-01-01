import CoulombR12.KernelDetails.Pointwise

/-! Exact minimum of the three bounds and its comparison with the regularized kernel. -/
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

def best (p q p' q' d : ℝ) := min (min ((q/p')^3) ((q'/p)^3)) ((d^3)⁻¹)

lemma combine (pp : 0 < p) (_qp : 0 < q) (_pp' : 0 < p') (qp' : 0 < q') (dp : 0 < d) :
    best p q p' q' d ≤ 8*((max (p/q') (p'/q)+d)^3)⁻¹ := by
  let l := max (p/q') (p'/q)
  have a : best p q p' q' d ≤ ((max l d)^3)⁻¹ := by
    rcases le_total l d with h|h
    · rw [max_eq_right h]
      exact min_le_right ..
    rw [max_eq_left h]
    apply le_trans (min_le_left ..)
    rcases le_total (p/q') (p'/q) with m|m
    · rw [show l = _ from max_eq_right m,←inv_pow,inv_div]
      exact min_le_left ..
    rw [show l = _ from max_eq_left m,←inv_pow,inv_div]
    exact min_le_right ..
  have lp : 0 < l := by unfold l;positivity
  have e : l+d ≤ 2 * max l d := by
    linarith only [le_max_left l d,le_max_right l d]
  have k := pow_le_pow_left₀ (add_nonneg lp.le dp.le) e 3
  refine a.trans ?_
  change ((max l d)^3)⁻¹ ≤ 8*((l+d)^3)⁻¹
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity)]
  linarith only [k]

theorem pair (ht : t ∈ Icc (-B.Tbar) B.T) (hu : t' ∈ Icc (-B.Tbar) B.T)
    (ne : t ≠ t') (short : |t'-t| ≤ Local.localTime B.L0) (cp : 0 < C)
    (pp : 0 < p) (qp : 0 < q) (pp' : 0 < p') (qp' : 0 < q')
    (X V Z U : ℝ → R3) :
    let L := large B C/(q*q')
    let l := max (p/q') (p'/q)
    let R := best p q p' q' |t-t'|
    (∫⁻ z, H B C p q X V t z * H B C p' q' Z U t' z ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (L*R)) ∧ L*R ≤ 8*L*((l+|t-t'|)^3)⁻¹ := by
  have cf := B.hCf
  have u := unitBallVolumeR3_pos
  have n : 0 ≤ large B C/(q*q') := by unfold large mass;positivity
  have a := by_mass B ht cp pp qp pp' qp' X V Z U t'
  have b := by_mass B hu cp pp' qp' pp qp Z U X V t
  rw [mul_comm q' q] at b
  simp_rw [mul_comm (H B C p' q' Z U t' _)] at b
  have c := by_density B ht hu ne short cp pp qp pp' qp' X V Z U
  dsimp only
  constructor
  · unfold best
    rw [mul_min_of_nonneg _ _ n,mul_min_of_nonneg _ _ n,ENNReal.ofReal_min,ENNReal.ofReal_min]
    exact le_min (le_min a b) c
  exact (mul_le_mul_of_nonneg_left (combine pp qp pp' qp'
    (abs_pos.mpr (sub_ne_zero.mpr ne))) n).trans_eq (by ring)

end
end CoulombR12.KernelDetails
