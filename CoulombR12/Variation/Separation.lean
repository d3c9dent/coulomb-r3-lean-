import CoulombR12.Variation.Absorb

/-! A scale times the remaining time controls the launch speed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Variation
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open Returns (growth growth_pos growth_one)
open Directional
variable {u f g h i j : ℝ → R3}
attribute [local irreducible] m

/-- Use phase stability either directly at the position or through the
terminal velocity. This argument also gives the finite-difference bound. -/
lemma scalar {A B X Y Z L G : ℝ} (a0 : 0 ≤ A) (b0 : 0 ≤ B) (st : A+B ≤ T)
    (x0 : 0 ≤ X) (z0 : 0 ≤ Z) (g : 1 ≤ G) (p : 0 < L) (c0 : 0 ≤ C)
    (hi : Y ≤ G*X) (lo : X ≤ G*max Z Y)
    (h : A*X^2+B*Y^2 ≤ L*(Z*Y+3*C*Z^2)) :
    (A+B)*X ≤ (T*G+G^3*L*(1+3*C))*Z := by
  have g0 := zero_lt_one.trans_le g
  have t := (add_nonneg a0 b0).trans st
  rw [add_mul (T*G)]
  rcases le_total Y Z with e|e
  · rw [max_eq_left e] at lo
    apply (mul_le_mul st lo x0 t).trans
    rw [← mul_assoc]
    exact le_add_of_nonneg_right (by positivity)
  rw [max_eq_right e] at lo
  apply le_add_of_nonneg_of_le (by positivity)
  rcases x0.eq_or_lt with u|u
  · rw [← u,mul_zero]; positivity
  have k : (A+B)*X^2 ≤ G^2*(A*X^2+B*Y^2) := by
    have m := pow_le_pow_left₀ x0 lo 2
    have n := mul_le_mul_of_nonneg_right
      (one_le_pow₀ g (n:=2)) (show 0 ≤ A*X^2 by positivity)
    linarith only [n,mul_le_mul_of_nonneg_left m b0]
  have j : Z*Y+3*C*Z^2 ≤ (1+3*C)*Z*(G*X) := by
    linarith only [mul_le_mul_of_nonneg_left hi z0,
      mul_le_mul_of_nonneg_left (e.trans hi) (show 0 ≤ 3*C*Z by positivity)]
  apply le_of_mul_le_mul_right _ u
  linarith only [k,mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left j p.le)) (sq_nonneg G)]

def scale (P : Density T) (d : ℝ) :=
  T*growth P+(growth P)^3*penalty P d*(1+3*cost P d)

theorem scale_pos (P : Density T) (d : ℝ) (t : 0 ≤ T) : 0 < scale P d := by
  have q := growth_pos P
  have i := cost_nn P d t
  have s := penalty_pos P d t
  unfold scale
  positivity

theorem Flight.separated (F : Flight P f u j a b)
    (hb : b ≤ S) (sT : S ≤ T) (q : Nonnegative P S)
    (d0 : 0 < d) (h : d ≤ b-a) :
    (S-(b-a))*‖u a‖ ≤ scale P d * ‖f b‖ := by
  have n := F.ha.trans (F.lt.le.trans F.hb)
  rw [show S-(b-a) = a+(S-b) by ring]
  exact scalar F.ha (sub_nonneg.mpr hb) (by linarith [F.lt]) (norm_nonneg _)
    (norm_nonneg _) (growth_one P n) (penalty_pos P _ n) (cost_nn P _ n)
    F.hi F.lo (F.absorb hb sT q d0 h)

end
end CoulombR12.Variation
