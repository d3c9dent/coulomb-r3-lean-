import CoulombR12.Angular.Global
import CoulombR12.Gauss.Small
import CoulombR12.Directional.Close

/-! Affine test arcs, junctions and the two endpoint costs. -/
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

def left (L t : ℝ) := (t/L) • axis 0
def right (L t : ℝ) := ((L+1+L-t)/L) • axis 0

lemma up (lp : 0 < L) :
    Arc (left L) (fun _ => (1/L) • axis 0) 0 L := by
  apply Arc.smooth lp.le (by unfold left; fun_prop) continuousOn_const
  exact fun t _ => ((hasDerivAt_id' t).div_const L).smul_const _

lemma down (lp : 0 < L) :
    Arc (right L) (fun _ => (-1/L) • axis 0) (L+1) (L+1+L) := by
  apply Arc.smooth (le_add_of_nonneg_right lp.le) (by unfold right; fun_prop) continuousOn_const
  exact fun t _ => (((hasDerivAt_id' t).const_sub (L+1+L)).div_const L).smul_const _

lemma flat (L : ℝ) : Arc (fun _ => axis 0) (fun _ => 0) L (L+1) :=
  Arc.smooth (by linarith) continuousOn_const continuousOn_const (fun t _ => hasDerivAt_const t _)

lemma cost (P : Density T) (g : Arc f u a b) (an : 0 ≤ a) (bt : b ≤ T)
    (h : ∀ t ∈ Icc a b, integrand P 0 f u t ≤ C) :
    score P 0 f u a b ≤ (b-a)*C := by
  have q := intervalIntegral.integral_mono_on g.le (g.int P 0 an bt) intervalIntegrable_const h
  rw [intervalIntegral.integral_const,smul_eq_mul] at q
  exact q

lemma edge (P : Density T) (g : Arc f u a b) (an : 0 ≤ a) (bt : b ≤ T)
    (lp : 0 < L) (e : b-a = L) (n : ∀ t, ‖u t‖ = 1/L) :
    score P 0 f u a b ≤ 1/L := by
  refine (cost P g an bt (C:=(1/L)^2) ?_).trans_eq ?_
  · intro t ht
    rw [integrand,sub_zero,one_mul,n]
    exact add_le_of_nonpos_right (Gauss.nonpos P ⟨an.trans ht.1,ht.2.trans bt⟩ _)
  rw [e]
  field_simp

end
end CoulombR12.RadialExample
