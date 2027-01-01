import CoulombR12.RadialExample.Tent

/-! A strictly negative trial with a unit-length plateau and two long linear segments. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RadialExample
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
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
open Isometries (Invariant)
open Angular (spin Separated)
open Exceptional (axis axis_norm)
open Directional (Arc score integrand m)
open Radial (Inside)
variable {I : Initial} {f u : ℝ → R3}
set_option synthInstance.maxSize 8192

lemma middle (P : Density T) (h : Invariant (P.f 0)) (lp : 0 < L) (le : L+1 ≤ T)
    (rp : 0 < r) (e : R < r) (g : ∀ t ∈ Icc L (L+1), Inside (P.f t) R) :
    score P 0 (fun _ => axis 0) (fun _ => 0) L (L+1) ≤ -2 / r^3 := by
  refine (cost P (flat L) lp.le le (C:=-2/r^3) ?_).trans_eq (by ring)
  intro t ht
  have m : t ∈ Icc 0 T := ⟨lp.le.trans ht.1,ht.2.trans le⟩
  have j := Radial.negative m (Isometries.invariant P h m) (g t ht) rp e (axis 0)
  simpa [integrand] using j

theorem test (P : Density (L+1+L)) (h : Invariant (P.f 0)) (rp : 0 < r) (e : R < r)
    (k : r^3 < L) (g : ∀ t ∈ Icc L (L+1), Inside (P.f t) R) :
    Directional.Negative P (L+1+L) := by
  have lp := (pow_pos rp 3).trans k
  have a : L+1 ≤ L+1+L := le_add_of_nonneg_right lp.le
  have u := edge P (up lp) le_rfl (by linarith) lp (sub_zero L) (by
    intro t; rw [norm_smul,Real.norm_of_nonneg (by positivity),axis_norm,mul_one])
  have v := edge P (down lp) (by linarith) le_rfl lp (by ring) (by
    intro t; rw [norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_one,abs_of_pos lp,axis_norm,mul_one])
  have y := middle P h lp a rp e g
  by_contra n
  unfold Directional.Negative at n
  push Not at n
  have q : ∀ i, Directional.Trial i (L+1+L) →
      0*Directional.kinetic i (L+1+L) ≤ Directional.action P i (L+1+L) := by
    intro i j; rw [zero_mul]; exact n i j
  have j := (up lp).close (flat L) (down lp) (by simp [left]) (by simp [left,lp.ne'])
    (by simp [right,lp.ne']) (by simp [right]) le_rfl q
  have m : 1/L < 1/r^3 := one_div_lt_one_div_of_lt (by positivity) k
  rw [show -2/r^3 = -2*(1/r^3) by ring] at y
  linarith only [j,m,u,v,y]

end
end CoulombR12.RadialExample
