import CoulombR12.FixedDetails.Impulse

/-! One scalar primitive controls every velocity increment of both members on all subintervals simultaneously. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.FixedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Anchor
open scoped Interval RealInnerProductSpace
variable {B : IntervalBackground} {N s t C τ a b L : ℝ} {X : ℝ → Pair} {x : Pair}
set_option synthInstance.maxSize 8192

def budget (B : IntervalBackground) (X : ℝ → Pair) (u : ℝ) :=
  speedR X u / 2 + 2*B.Emax*u

lemma norm_force (B : IntervalBackground) (np : 0 < N) (X : ℝ → Pair) (u : ℝ) :
    ‖driftOnInterval B N u (X u)‖ ≤ B.Emax + pairNorm N X u := by
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · exact max_le (B.hE_bound_global ..) (B.hE_bound_global ..)
  have j : ‖pairForce N (sep (X u))‖ = pairNorm N X u := by
    rw [pairForce,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ N⁻¹),norm_coulombK,
      pairNorm,mul_inv]
  exact max_le j.le (by rw [norm_neg,j])

theorem increment (h : Motion B N L X) (ha : a ∈ Icc 0 B.T) (hb : b ∈ Icc 0 B.T) (ab : a ≤ b) :
    ‖Anchor.speed (X b) - Anchor.speed (X a)‖ ≤ budget B X b - budget B X a := by
  have sub := uIcc_subset_Icc ha hb
  have i := ((drift_contOnInterval h.c (le_refl B.T) h.pos N).mono sub).intervalIntegrable
    (μ:=volume)
  have j := ((pairNorm_cont h).mono sub).intervalIntegrable (μ:=volume)
  have d (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun r => Anchor.speed (X r)) (driftOnInterval B N t (X t)) t := by
    have v := h.eq t (sub ht)
    simpa only [Anchor.speed,driftOnInterval,pos,externalOnInterval,Prod.mk_add_mk,
      sub_eq_add_neg] using v.v₁.prodMk v.v₂
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt d i]
  refine (intervalIntegral.norm_integral_le_integral_norm ab).trans
    ((intervalIntegral.integral_mono_on ab i.norm (intervalIntegrable_const.add j)
      (fun u _ => norm_force B h.np X u)).trans ?_)
  rw [intervalIntegral.integral_add intervalIntegrable_const j,intervalIntegral.integral_const,
    smul_eq_mul]
  unfold budget
  linarith only [impulse h ha hb ab]

end
end CoulombR12.FixedDetails
