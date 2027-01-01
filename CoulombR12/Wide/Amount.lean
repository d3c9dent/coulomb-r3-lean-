import CoulombR12.Wide.Joint

/-! A common constant for the time thickening, launch errors and changes of the comparison trajectory. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Wide
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
open Exceptional Returns
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
open Rectangular
variable {X B : R3 →L[ℝ] R3} {j g u : R3} {f : R3 →L[ℝ] ℝ}
  {D : ℝ} {l : Launch} {Y : Piece} {I J : Set ℝ} {e : Site}

open Exceptional.Rank (start kick drift drift_nn date_change shifted shifted_norm remainder)
variable {z' : PhasePoint} {w' : R3} {i k : Axis}

def amount (A B D F : ℝ) := 8*(A+B)+3*D+2*F+2

lemma amt_nn {A B F : ℝ} (an : 0 ≤ A) (bn : 0 ≤ B) (dn : 0 ≤ D) (fn : 0 ≤ F) :
    F ≤ amount A B D F := by unfold amount; linarith

lemma amt_le {A B F x y : ℝ} (an : 0 ≤ A) (bn : 0 ≤ B) (dn : 0 ≤ D) (fn : 0 ≤ F)
    (pp : 0 < p) (pu : p ≤ 1) (ln : 0 ≤ x+y) (un : 0 ≤ q) (uq : q ≤ x+y + 2*p) :
    2*p*F + ((p+p) + D*p^(0.45:ℝ)*q + (A*(q+(x+y))^2 + B*q^2)) ≤
      remainder (amount A B D F) p x y := by
  let L := x+y
  change 0 ≤ L at ln
  change q ≤ L+2*p at uq
  have a : (q+L)^2 ≤ 8*(L^2+p) := by
    refine (pow_le_pow_left₀ (by positivity) (add_le_add_left uq L) 2).trans ?_
    nlinarith only [sq_nonneg (L-p),mul_le_mul_of_nonneg_left pu pp.le]
  have b := (pow_le_pow_left₀ un (le_add_of_nonneg_right ln) 2).trans a
  have n : 0 ≤ p^(0.45:ℝ) := by positivity
  have u : p^(0.45:ℝ) ≤ 1 := Real.rpow_le_one pp.le pu (by norm_num)
  have d : D*p^(0.45:ℝ)*q ≤ D*(p^(0.45:ℝ)*L+2*p) := by
    refine (mul_le_mul_of_nonneg_left uq (by positivity : 0 ≤ D*p^(0.45:ℝ))).trans ?_
    linarith only [mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ D*p)]
  unfold remainder
  change 2*p*F+((p+p)+D*p^(0.45:ℝ)*q+(A*(q+L)^2+B*q^2)) ≤
    amount A B D F * (p+(L+p^(0.45:ℝ))*L)
  have h : 0 ≤ (3*D+2*F+2)*L^2 := by positivity
  have i : 0 ≤ (8*(A+B)+2*D+2*F+2)*p^(0.45:ℝ)*L := by positivity
  unfold amount
  linarith only [mul_le_mul_of_nonneg_left a an,mul_le_mul_of_nonneg_left b bn,d,h,i,
    mul_nonneg dn pp.le]

def price (P : Density T) (R D : ℝ) :=
  amount (cost P (2*R+1)) P.M D (Rank.factor P R D)

theorem price_le (P : Density T) (tn : 0 ≤ T) (rn : 0 ≤ R) (dn : 0 ≤ D) :
    Rank.factor P R D ≤ price P R D :=
  amt_nn (cost_nn P tn (by positivity)) P.m_nonneg dn (Rank.factor_nn P rn D)

theorem price_nn (P : Density T) (tn : 0 ≤ T) (rn : 0 ≤ R) (dn : 0 ≤ D) :
    0 ≤ price P R D := (Rank.factor_nn P rn D).trans (price_le P tn rn dn)

end
end CoulombR12.Wide
