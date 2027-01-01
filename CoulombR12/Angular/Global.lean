import CoulombR12.Angular.Support
import CoulombR12.Angular.Extend

/-! A solution on every finite interval for the rotationally invariant input with an angular gap. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Angular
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
open Radial (coeff mass nonneg unit profile)
variable {I : Initial} {X V : ℝ → R3} {f g : ℝ → ℝ}
set_option synthInstance.maxSize 8192

variable {D : C11.Datum}

theorem confinement (h : Invariant D.p) (k : Separated D.p) (e : P.f 0 = D.p)
    (ht : t ∈ Icc 0 T) (le : t ≤ S) (ne : P.f t z ≠ 0) :
    ‖z‖ ≤ max (radius D + (Window.speed D+1)*S) (Window.speed D+1) := by
  have o := left_mem_Icc.mpr (ht.1.trans ht.2)
  have y := P.pos_step ht o ht z
  rw [P.move_self ht] at y
  have b : ‖z.1 - (P.move t 0 z).1‖ ≤ (Window.speed D+1)*S := by
    rw [y]
    have a := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t)
      (f:=fun r => (P.move t r z).2) (C:=Window.speed D+1)
      (fun r hr => by
        have m := uIcc_subset_Icc o ht (uIoc_subset_uIcc hr)
        exact speed h k e m (z:=P.move t r z) (by rw [P.move_conserves ht m]; exact ne))
    rw [sub_zero,abs_of_nonneg ht.1] at a
    exact a.trans (mul_le_mul_of_nonneg_left le (add_nonneg (Window.speed_nn D) zero_le_one))
  have i := initial D (z:=P.move t 0 z) (by rw [← e,P.move_conserves ht o]; exact ne)
  rw [Prod.norm_def]
  apply max_le_max _ (speed h k e ht ne)
  exact (norm_le_norm_sub_add z.1 (P.move t 0 z).1).trans
    ((add_le_add b ((norm_fst_le _).trans i)).trans_eq (add_comm _ _))

theorem global (D : C11.Datum) (h : Invariant D.p) (k : Separated D.p) (S : ℝ) :
    ∃ P : Density S, P.f 0 = D.p := by
  have a := Window.height_pos D
  have b := Window.vol_pos D
  apply extend D S (max (radius D + (Window.speed D+1)*S) (Window.speed D+1))
    (5*(4*Real.pi*(Window.height D*Window.vol D))) (by positivity)
  intro T P tn le e
  refine ⟨fun _ ne => confinement h k e (right_mem_Icc.mpr tn) le ne,fun t ht => ?_⟩
  exact Radial.bound ht (Isometries.invariant P (by rwa [e]) ht) (spatial h k e ht)

theorem smooth_global (I : Initial) (h : Invariant I.p) (k : Separated I.p) (S : ℝ) :
    ∃ P : Density S, P.f 0 = I.p := global (Warm.ofInitial I) h k S

end
end CoulombR12.Angular
