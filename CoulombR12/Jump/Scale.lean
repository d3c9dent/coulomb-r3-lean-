import CoulombR12.Jump.Bounds

/-! The auxiliary radii are deliberately enlarged by small powers. The physical tolerance and hard duration retain the exponents 1/20 and 1/4. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe
variable {T R s t A C L D a c q M : ℝ} {P : Density T}

def duration (N : ℝ) := N^(-(1/4:ℝ))
def width (C N : ℝ) := C * roughDelta N^(150:ℝ)

structure Scale (P : Density T) (C D N : ℝ) : Prop where
  one : 1 < N
  cp : 1 ≤ C
  small : C*roughDelta N ≤ 1
  narrow : (growth P+1)*N^jumpExp ≤ 1
  rates : Rates P C D (duration N) (width C N) (roughDelta N) (N^snapExp) (N^freeExp) (N^jumpExp)
  margin : Jump.margin P C (duration N) (width C N) (roughDelta N) ≤ N^freeExp

theorem scales (P : Density T) (tn : 0 ≤ T) (cp : 1 ≤ C) (dn : 0 ≤ D) :
    ∀ᶠ N : ℝ in atTop, Scale P C D N := by
  have c := zero_lt_one.trans_le cp
  have i := entry_nn P tn c.le zero_le_one
  have j := error_nn P tn c.le zero_le_one c.le
  have m := growth_pos P
  filter_upwards [eventually_gt_atTop (1:ℝ), Route.constants C c.le
    (show exponent < 0 by norm_num [exponent]),
    Route.constants (growth P+1) (by positivity) (show jumpExp < 0 by norm_num [jumpExp]),
    Route.constants (entry P C 1 + C + D + C + D) (by positivity)
      (show exponent*↑(3:ℕ) < snapExp by norm_num [exponent,snapExp]),
    Route.constants (error P C 1 C+growth P+C) (by positivity)
      (show exponent*↑(6:ℕ) < freeExp by norm_num [exponent,freeExp]),
    Route.constants (error P C 1 C+C) (by positivity) (show -(1/20:ℝ) < jumpExp by norm_num [jumpExp]),
    Route.constants ((error P C 1 C+growth P+C)*growth P) (by positivity)
      (show exponent*↑(6:ℕ) < freeExp by norm_num [exponent,freeExp])]
      with N n w r u v f k
  have b := zero_lt_one.trans n
  rw [Real.rpow_zero] at w r
  rw [Real.rpow_mul_natCast b.le] at u v k
  have h : duration N ≤ N^(-(1/20:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le n.le (by norm_num : -(1/4:ℝ) ≤ -(1/20:ℝ))
  have t (l : ℕ) (d : -(1/20:ℝ) ≤ exponent*l) : N^(-(1/20:ℝ)) ≤ (N^exponent)^l :=
    (Real.rpow_le_rpow_of_exponent_le n.le d).trans_eq (Real.rpow_mul_natCast b.le _ _)
  have y := t 3 (by norm_num [exponent])
  have z := t 6 (by norm_num [exponent])
  obtain ⟨p,g,o,nn⟩ := short_errors P tn c.le dn h y z
  have dp : 0 < N^exponent := Real.rpow_pos_of_pos b _
  have du : N^exponent < 1 := Real.rpow_lt_one_of_one_lt_of_neg n (by norm_num [exponent])
  have de : (N^exponent)^6 < N^exponent/C := by
    rw [lt_div_iff₀ c]
    have e := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ (N^exponent)^5)
    have q := pow_lt_self_of_lt_one₀ dp du (by decide : 1 < (5:ℕ))
    exact lt_of_le_of_lt (by linarith only [e]) q
  refine ⟨n,cp,w,r,?_,?_⟩
  · rw [width,Tree.radius_eq b]
    exact ⟨dp,du.le,Real.rpow_pos_of_pos b _,h.trans y,c.le,dn,by positivity,de,
      p.trans u,g.trans v,o.trans f⟩
  rw [width,Tree.radius_eq b]
  exact nn.trans k


end
end CoulombR12.Jump
