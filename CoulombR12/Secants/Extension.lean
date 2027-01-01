import CoulombR12.Slices.Near
import CoulombR12.Slices.Joint

/-! Continuous extension of a two-flight difference down to zero separation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Secants
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Exceptional (dFlow blockA blockB dFlow_deriv dFlow_cont blockB_cont)
open Returns (growth)
open scoped RealInnerProductSpace Interval
variable {T a b s t r c d ε δ : ℝ} {x v w ξ η : R3} {z y : PhasePoint} {P : Density T}
attribute [local irreducible] Density.move
open Shooting
open Exceptional (global_taylor Taylor Taylor_nn dPos dPos_deriv)
open Returns
variable {α p q R : ℝ} {h : PhasePoint}

/-- Extended divided difference, in both components of phase space. -/
def sec (P : Density T) (a b : ℝ) (z h : PhasePoint) (α : ℝ) : PhasePoint :=
  if α = 0 then dFlow P a b z h
  else α⁻¹ • (P.move a b (z+α • h) - P.move a b z)

@[simp] lemma sec_zero (P : Density T) (a b : ℝ) (z h : PhasePoint) :
    sec P a b z h 0 = dFlow P a b z h := ite_eq_left rfl

lemma sec_ne (P : Density T) (a b : ℝ) (z h : PhasePoint) (e : α ≠ 0) :
    sec P a b z h α = α⁻¹ • (P.move a b (z+α • h) - P.move a b z) := ite_eq_right e

lemma approximation (P : Density T) (ht : 0 ≤ T) (a b : ℝ) (z h : PhasePoint) (α : ℝ) :
    ‖sec P a b z h α - dFlow P a b z h‖ ≤ Taylor P * ‖h‖^2 * |α| := by
  by_cases e : α = 0
  · simp [e]
  have l := global_taylor P ht a b z (α • h)
  rw [map_smul,norm_smul,Real.norm_eq_abs] at l
  rw [sec_ne _ _ _ _ _ e,← inv_smul_smul₀ e (dFlow P a b z h),← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr e)]
  exact l.trans_eq (by ring)

variable {X : Type*} [TopologicalSpace X]

lemma sec_cont (P : Density T) (ht : 0 ≤ T) {a b α : X → ℝ} {z h : X → PhasePoint}
    (ca : Continuous a) (cb : Continuous b) (cz : Continuous z) (ch : Continuous h)
    (cα : Continuous α) :
    Continuous (fun x => sec P (a x) (b x) (z x) (h x) (α x)) := by
  let V (x : X) := dFlow P (a x) (b x) (z x) (h x)
  let F (x : X) := sec P (a x) (b x) (z x) (h x) (α x)
  have cv : Continuous V := dFlow_cont P ht ca cb cz ch
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto F (𝓝 x) (𝓝 (F x))
  by_cases e : α x = 0
  · have gf : Tendsto (fun y => Taylor P * ‖h y‖^2 * |α y|) (𝓝 x) (𝓝 0) := by
      have gc : Continuous (fun y => Taylor P * ‖h y‖^2 * |α y|) := by fun_prop
      simpa only [e,abs_zero,mul_zero] using gc.tendsto x
    have k : Tendsto (fun y => F y - V y) (𝓝 x) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (fun y => approximation P ht _ _ _ _ _) gf)
    rw [show F x = V x by simp [F,V,e] ]
    have b' := k.add (cv.tendsto x)
    rw [zero_add] at b'
    exact b'.congr' (Eventually.of_forall fun y => sub_add_cancel _ _)
  · have y := (P.move_cont ca cb (cz.add (cα.smul ch))).sub (P.move_cont ca cb cz)
    rw [show F x = _ from sec_ne P _ _ _ _ e]
    apply ((cα.continuousAt.inv₀ e).smul y.continuousAt).tendsto.congr'
    filter_upwards [cα.continuousAt.eventually_ne e] with t ht
    exact (sec_ne P _ _ _ _ ht).symm

end
end CoulombR12.Secants
