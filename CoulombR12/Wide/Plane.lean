import CoulombR12.Wide.Grid
import CoulombR12.Exceptional.Rank.Slicing

/-! Two dimensional bound, uniform over all translated unit squares. -/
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

open Exceptional.Rank (lineCost remainder real_time_mono)

def planar (p M : ℝ) (E : Set (ℝ × ℝ)) : Prop :=
  ∀ r s, (r,s) ∈ E → ∃ j y, goodPair p j y ∧ ‖j‖ ≤ M ∧ ‖y‖ ≤ M ∧
    ∀ a t, (a,t) ∈ E → ‖(t-s) • j + (a-r) • y‖ ≤ remainder M p |t-s| |a-r|

theorem square (pp : 0 < p) (pu : p ≤ 1) (ac : Accurate p M) (ex : ExactLine p M)
    {E : Set (ℝ × ℝ)} (cl : IsClosed E) (e : planar p M E) :
    ((times 1).prod (times 1)).real E ≤ 108 * p^(1.107:ℝ) := by
  have u (x : ℝ) (h : x ∈ Icc (0:ℝ) 1) : |x| ≤ 1 := by rw [abs_of_nonneg h.1]; exact h.2
  let U := {r | ∃ t ∈ Icc (0:ℝ) 1, (r,t) ∈ E}
  have m : MeasurableSet U := (project isCompact_Icc cl).measurableSet
  have h : (times 1).real U ≤ 18 * p^(0.115:ℝ) := by
    have b := grid_volume (H:=fun r t => (r,t) ∈ E) (U:=U ∩ Icc 0 1)
      zero_le_one zero_le_one pp pu
      (by rintro r ⟨⟨t,ht,h⟩,hr⟩; exact ⟨u r hr,t,u t ht,h⟩)
      (by
        intro s t r a h g x y
        obtain ⟨_,_,b,j,c,z⟩ := e r s h
        exact b.narrow ac j c x y (z a t g))
    rw [times, measureReal_restrict_apply m]
    exact b.2.trans_eq (by unfold lineCost; ring)
  let c := 6 * p^(0.992:ℝ)
  have v (r : ℝ) : fibre (times 1) E r ≤ U.indicator (fun _ => c) r := by
    rw [fibre, times,measureReal_restrict_apply (cl.measurableSet.preimage
      (show Measurable (Prod.mk r : ℝ → ℝ × ℝ) from measurable_const.prodMk measurable_id))]
    by_cases hr : r ∈ U
    · rw [indicator_of_mem hr]
      apply (small_fibre pp pu (U:=Prod.mk r ⁻¹' E ∩ Icc 0 1)
        (fun t h => u t h.2) ?_).2
      intro s hs t ht l
      obtain ⟨j,y,g,_,_,z⟩ := e r s hs.1
      apply ex _ (abs_nonneg _) l
      have k := z r t ht.1
      rw [sub_self,zero_smul,add_zero,abs_zero,norm_smul,Real.norm_eq_abs] at k
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left g.1 (abs_nonneg _)).trans k
    have q : Prod.mk r ⁻¹' E ∩ Icc 0 1 = ∅ := eq_empty_of_forall_notMem
      fun t g => hr ⟨t,g.2,g.1⟩
    rw [q,measureReal_empty, indicator_of_notMem hr]
  obtain ⟨i,l⟩ := fibre_fubini (μ:=times 1) (ν:=times 1) cl.measurableSet
  rw [l]
  refine (integral_mono i ((integrable_const c).indicator m) v).trans ?_
  rw [integral_indicator m,setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h (by unfold c; positivity : 0 ≤ c)).trans_eq ?_
  unfold c
  rw [show (1.107:ℝ) = 0.115+0.992 by norm_num,Real.rpow_add pp]
  ring

end
end CoulombR12.Wide
