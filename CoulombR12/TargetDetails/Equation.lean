import CoulombR12.Exceptional.GroupDefect

/-! On the interior of a test interval, the corrected velocity solves the stated uncut interaction equation pointwise. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TargetDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace
open Exceptional Returns
open ContinuousLinearMap (adjoint adjoint_inner_left)
variable {T R M N Q p c d a b r q h k L ε A : ℝ}
  {f : R3 →L[ℝ] ℝ} {B B' X X' P : R3 →L[ℝ] R3} {j v j' u w w' g x y : R3}
set_option synthInstance.maxSize 8192

open CoulombR3.Section2.Background Exceptional.Application
attribute [local irreducible] Density.move
variable {m n : ℕ} {G s t : ℝ} {S : GroupSystem m} {i : Fin m} {D : Density T}

theorem equation (h : Application.Group D S G) (i : Fin m) (ht : t ∈ interior S.J) :
    HasDerivAt (S.u i) (selfField D.f t (S.x i t) +
      S.N⁻¹ • ∑ j ∈ S.partners i, coulombK (S.x i t - S.x j t)) t := by
  let f := fun u => pairForce S i u + accel D (state S i) u
  have ct : ContinuousOn (state S i) S.J := (S.hx_cont i).prodMk (S.hv_cont i)
  have c : ContinuousOn f S.J := (S.coulombSum_continuousOn i).add (ca D ct h.dates)
  have a := mem_interior_iff_mem_nhds.mp ht
  have b := interior_subset ht
  have u := c.integrableOn_Icc (μ:=volume)
  have g := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem u.aestronglyMeasurable a
  have d := intervalIntegral.integral_hasDerivAt_right
    (u.mono_set (uIcc_subset_Icc b b)).intervalIntegrable g (c.continuousAt a)
  rw [add_comm]
  refine (d.add_const (S.u i t)).congr_of_eventuallyEq ?_
  filter_upwards [a] with y hy
  apply sub_eq_iff_eq_add.mp
  rw [S.hu_int i _ b _ hy]
  apply intervalIntegral.integral_congr
  intro r hr
  have p := uIcc_subset_Icc b hy hr
  simp only [h.force i r p,h.extra i r p,add_zero]
  rfl

def corrected (S : GroupSystem m) (i : Fin m) (a : ℝ) : PhasePoint :=
  (S.x i a,S.u i a)

lemma initial (h : Application.Group D S G) (gn : 0 ≤ G) (i : Fin m) (ha : a ∈ S.J) :
    dist (state S i a) (corrected S i a) ≤ G*quarter S.N := by
  rw [state,corrected,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm,S.hv_eq i a ha,
    add_sub_cancel_left]
  exact (h.shift i a ha).trans (mul_le_mul_of_nonneg_left (speed_order h.large) gn)

end
end CoulombR12.TargetDetails
