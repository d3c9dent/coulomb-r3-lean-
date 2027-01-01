import CoulombR12.Rectangular.Shared
import CoulombR12.Exceptional.Discount

/-! Cost in F minus H for the actual existential choice of the target and its interval. -/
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

open Rectangular
variable {K : Set PhasePoint} {J : Set ℝ} {D : ℝ}

lemma intermediate (P : Density T) (tn : 0 ≤ T) (R : ℝ) (dn : 0 ≤ D) (dp : 0 < d) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ K : Set PhasePoint, IsClosed K →
    ∀ J : Set ℝ, Short P J →
      SharedBound P K R d D p (packConstant R) (shared P K R d D p J) := by
  filter_upwards [sharedlemma P tn R dn dp,self_mem_nhdsWithin] with p h pp K hk J j l hl
  have hp : 0 < p := pp
  by_cases a : l.1 ∈ Icc 0 T
  · have b := middle_low hl
    have e := h K hk J j l a (by norm_num;norm_num at b;exact b)
    norm_num at e ⊢
    exact e
  have u : Prod.mk l ⁻¹' shared P K R d D p J = ∅ :=
    Set.eq_empty_of_forall_notMem (fun _ m => a m.1)
  have z := pack_nn R
  rw [u,measureReal_empty,measure_empty]
  exact ⟨ENNReal.zero_ne_top,by positivity⟩

theorem expense (P : Density T) (tn : 0 ≤ T) (R M : ℝ) (dn : 0 ≤ D) (dp : 0 < d) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ K : Set PhasePoint, IsClosed K →
    TotalBound P K R d D p M → ∀ J : Set ℝ, IsClosed J → Short P J →
    let U := shared P K R d D p J
    let E := staying P (limited P K R d D p U) (p^(0.000001:ℝ))
    volume E ≠ ⊤ ∧
      volume.real E ≤ M * packConstant R * p^(0.989+1.08-2*(1/40000)-0.000001:ℝ) := by
  filter_upwards [intermediate P tn R dn dp,self_mem_nhdsWithin]
    with p e pp K hk total J cj hj
  let U := shared P K R d D p J
  have u := (shared_closed P tn hk R d p dn cj).measurableSet
  have g := e K hk J hj
  have m := hk.measurableSet
  have hp : 0 < p := pp
  have b := (level_volume P m R (d/2) (radius P R D p)
    (Real.rpow_pos_of_pos hp (2.01:ℝ))).1
  have s : middle P K R d D p ⊆
      level P K R (d/2) (radius P R D p) (p^(2.01:ℝ)) := sdiff_subset
  have k := (measureReal_mono s b).trans (two_levels m hp total).2
  have f (l : Launch) (hl : l ∈ middle P K R d D p) :
      volume (Prod.mk l ⁻¹' limited P K R d D p U) ≠ ⊤ ∧
      volume.real (Prod.mk l ⁻¹' limited P K R d D p U) ≤ packConstant R * p^(1.07995:ℝ) := by
    have et : Prod.mk l ⁻¹' limited P K R d D p U = Prod.mk l ⁻¹' U := by
      ext y
      exact ⟨fun e => e.1,fun e => ⟨e,hl,trivial⟩⟩
    rw [et]
    exact g l hl
  rw [show (0.989+1.08-2*(1/40000)-0.000001:ℝ) = 0.989+1.07995-0.000001 by norm_num]
  exact staying_power (γ:=0.000001) P (limited_meas P m R d D p u)
    (middle_meas P m _ _ _ _) (ne_top_of_le_ne_top b (measure_mono s)) (pack_nn R)
    (fun _ z => z.2.1) hp k f

end
end CoulombR12.TargetDetails
