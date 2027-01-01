import CoulombR12.Radial.Outside

/-! The tangential eigenvalue is nonnegative, including at the origin by continuity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Radial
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
open Exceptional (axis axis_norm basis_expansion)
open Directional (form)
open CoulombR3.Section4.InitialWindow (Sphere₂ surface surface_mass unit_norm)
attribute [local irreducible] Density.J
variable {I : Initial}
set_option synthInstance.maxSize 8192

lemma coefficient (P : Density T) (t r : ℝ) :
    coeff P t r = mass P t r / r^3 := by
  by_cases e : r = 0
  · simp [e,coeff,mass]
  rw [coeff,mass]
  field_simp

lemma nonneg (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) (rn : 0 ≤ r) :
    0 ≤ coeff P t r := by
  rw [coefficient]
  exact div_nonneg (unit ht h rn).1 (by positivity)

lemma transversal (v : R3) : ∃ w : R3, w ≠ 0 ∧ ⟪w,v⟫ = 0 := by
  by_contra! h
  let l := (innerSL ℝ v).toLinearMap
  have i : Injective l := by
    intro x y e
    apply sub_eq_zero.mp
    by_contra a
    apply h (x-y) a
    rw [real_inner_comm,inner_sub_right]
    exact sub_eq_zero.mpr e
  have m := l.range.finrank_le
  rw [LinearMap.finrank_range_of_inj i,Module.finrank_self,
    show Module.finrank ℝ R3 = 3 by simp [R3] ] at m
  omega

lemma extend_origin {f : R3 → ℝ} (c : ContinuousAt f 0) (v : R3)
    (g : ∀ x : R3, 0 < ‖x‖ → ⟪x,v⟫ = 0 → 0 ≤ f x) : 0 ≤ f 0 := by
  obtain ⟨w,e,k⟩ := transversal v
  have d : Tendsto (fun r : ℝ => r • w) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have m : Continuous (fun r : ℝ => r • w) := continuous_id.smul continuous_const
    simpa only [zero_smul] using (m.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  apply ge_of_tendsto (c.tendsto.comp d)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact g (r • w) (norm_pos_iff.mpr (smul_ne_zero (ne_of_gt hr) e))
    (by rw [real_inner_smul_left,k,mul_zero])

theorem tangent (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) (e : ⟪x,v⟫ = 0) :
    0 ≤ form (P.J t x) v := by
  have g (y : R3) (yp : 0 < ‖y‖) (j : ⟪y,v⟫ = 0) : 0 ≤ form (P.J t y) v := by
    obtain ⟨D,q⟩ := jacobian ht h yp
    rw [form,q,j,mul_zero,zero_smul,add_zero,real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact mul_nonneg (nonneg ht h yp.le) (sq_nonneg _)
  by_cases a : x = 0
  · subst x
    exact extend_origin (f:=fun y => form (P.J t y) v)
      (continuousAt_const.inner (𝕜:=ℝ) ((P.dj t ht 0).continuousAt.clm_apply continuousAt_const)) v g
  exact g x (norm_pos_iff.mpr a) e

end
end CoulombR12.Radial
