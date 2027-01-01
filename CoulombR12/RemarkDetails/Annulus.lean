import CoulombR12.Secants.Sum

/-! The annular return volume in (velocity, observation time). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RemarkDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace
variable {T R d γ : ℝ}

open Secants
open Returns (pre)
attribute [local irreducible] Density.move

/-- The exact annular estimate from Remark (S). The trivial volume bound
on the band and the small-target estimate are used on opposite sides of
p = α. The observation time is one of the integration coordinates. -/
theorem annular {K : Set PhasePoint} (P : Density T) (ht : 0 ≤ T) (h : Two P K)
    (m : IsClosed K) (R : ℝ) (hd : 0 < d) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
      ∀ a ∈ Icc 0 T, ∀ x v : R3, ‖((x,v):PhasePoint)‖ ≤ R → pre P (a,x) v ∈ K →
      ∀ α : ℝ, 0 < α → α ≤ ε → ∀ p : ℝ, 0 ≤ p →
      volume.real (event P a x v d p ∩ band v α) ≤
        C * α^3 * min 1 ((p/α)^3) := by
  obtain ⟨ε,B,ep,_,bp,fee⟩ := Secants.bound P ht h m R hd
  let C := max B (8 * unitBallVolumeR3 * volume.real (Icc 0 T))
  refine ⟨ε,C,ep,bp.trans (le_max_left ..),?_⟩
  intro a ha x v hx k α hp hu p pn
  let H := event P a x v d p ∩ band v α
  have hm : MeasurableSet H := (event_closed P a x v d p).measurableSet.inter
    ((measurableSet_le measurable_const (measurable_fst.dist measurable_const)).inter
      (measurableSet_le (measurable_fst.dist measurable_const) measurable_const))
  rcases le_total p α with l | l
  · have small : (p/α)^3 ≤ (1:ℝ) := pow_le_one₀ (div_nonneg pn hp.le) ((div_le_one hp).mpr l)
    rw [min_eq_right small,show C*α^3*(p/α)^3 = C*p^3 from by field_simp]
    exact (fee a ha x v hx k α hp hu p pn H hm Subset.rfl).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  have big : 1 ≤ (p/α)^3 := one_le_pow₀ ((one_le_div hp).mpr l)
  rw [min_eq_left big,mul_one]
  let U := closedBall v (2*α) ×ˢ Icc (0:ℝ) T
  have sub : H ⊆ U := fun _ hy => ⟨hy.2.2,hy.1.1⟩
  have fin : volume U ≠ ⊤ := ((isCompact_closedBall _ _).prod isCompact_Icc).measure_lt_top.ne
  apply (measureReal_mono sub fin).trans
  unfold U
  rw [Measure.volume_eq_prod,measureReal_prod_prod,volume_real_closedBall_R3 _ (by positivity)]
  rw [show (2*α)^3 * unitBallVolumeR3 * volume.real (Icc 0 T) =
    (8*unitBallVolumeR3*volume.real (Icc 0 T))*α^3 by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end
end CoulombR12.RemarkDetails
