import CoulombR12.Wide.Directions

/-! Averaging over translations gives ambient volume without choosing complementary coordinate axes. -/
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

def supportBox (L : ℝ) := closedBall (0 : Space) (L+2)

lemma box_finite (L : ℝ) : volume (supportBox L) ≠ ⊤ :=
  (isCompact_closedBall _ _).measure_lt_top.ne

lemma unit_square : ((times 1).prod (times 1)).real univ = 1 := by
  rw [←univ_prod_univ,measureReal_prod_prod,times,
    measureReal_restrict_apply MeasurableSet.univ,univ_inter,Real.volume_real_Icc]
  norm_num

lemma average {E : Set Space} (m : MeasurableSet E) (b : ∀ h ∈ E, ‖h‖ ≤ L) (i k : Axis)
    (a : ∀ h : Space, ((times 1).prod (times 1)).real {x | h + layout i k x ∈ E} ≤ C) :
    volume.real E ≤ volume.real (supportBox L) * C := by
  let μ : Measure Space := volume.restrict (supportBox L)
  have : IsFiniteMeasure μ := ⟨by unfold μ; rw [Measure.restrict_apply_univ]; exact (box_finite _).lt_top⟩
  let ν := (times 1).prod (times 1)
  let G := {u : Space × Square | u.1 + layout i k u.2 ∈ E}
  have mg : MeasurableSet G := m.preimage (measurable_fst.add
    ((layout_cont i k).measurable.comp measurable_snd))
  have lo : volume.real E ≤ (μ.prod ν).real G := by
    obtain ⟨hi,u⟩ := fibre_reverse (μ:=μ) (ν:=ν) mg
    rw [u]
    have r : ∀ᵐ x ∂ν, x ∈ (Icc 0 1 ×ˢ Icc (0:ℝ) 1) := by
      unfold ν times
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    refine le_trans (le_of_eq ?_) (integral_mono_ae (integrable_const (volume.real E)) hi
      (r.mono ?_))
    · rw [integral_const,smul_eq_mul,show ν.real univ = 1 from unit_square,one_mul]
    intro x hx
    have w : ‖layout i k x‖ ≤ 2 := by
      refine (layout_bound i k _).trans ?_
      rw [abs_of_nonneg hx.1.1,abs_of_nonneg hx.2.1]
      linarith [hx.1.2,hx.2.2]
    let H := (fun h : Space => h + layout i k x) ⁻¹' E
    have hm : MeasurableSet H := m.preimage (measurable_id.add measurable_const)
    have sub : H ⊆ supportBox L := by
      intro h hg
      rw [supportBox,mem_closedBall_zero_iff]
      have t := norm_sub_le_norm_add h (layout i k x)
      linarith only [b _ hg,w,t]
    change volume.real E ≤ (volume.restrict (supportBox L)).real H
    rw [measureReal_restrict_apply hm,inter_eq_self_of_subset_left sub]
    have t (w : Space) : MeasurePreserving (fun z : Space => z+w) volume volume :=
      ((measurePreserving_add_right volume w.1.1).prod
        (measurePreserving_add_right volume w.1.2)).prod (measurePreserving_add_right volume w.2)
    exact ((t (layout i k x)).measureReal_preimage m.nullMeasurableSet).symm.le
  exact (lo.trans (fibre_bound (μ:=μ) (ν:=ν) mg (Eventually.of_forall a))).trans_eq
    (by unfold μ; rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter])

end
end CoulombR12.Wide
