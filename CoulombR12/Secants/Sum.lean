import CoulombR12.Secants.Dyadic
import CoulombR12.Secants.Band

/-! Integrated target volume on a fixed neighbourhood of the diagonal. -/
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

variable {K : Set PhasePoint} {C : ℝ} {A : Param} {H : Set Vars}

/-- A single velocity fibre, with the observation time included. -/
def localHit (P : Density T) (a : ℝ) (x v : R3) (d p r : ℝ) :=
  event P a x v d p ∩ (closedBall v r ×ˢ Icc 0 T)

theorem compact_hit (P : Density T) (a : ℝ) (x v : R3) (d p r : ℝ) :
    IsCompact (localHit P a x v d p r) :=
  ((isCompact_closedBall _ _).prod isCompact_Icc).inter_left (event_closed P a x v d p)

theorem core (P : Density T) (a : ℝ) (x v : R3) (d p : ℝ) (hr : 0 < r) (he : r ≤ p) :
    volume.real (localHit P a x v d p r) ≤
      unitBallVolumeR3 * volume.real (Icc 0 T) * p^3 := by
  let U := closedBall v r ×ˢ Icc (0:ℝ) T
  have j : volume U ≠ ⊤ := ((isCompact_closedBall _ _).prod isCompact_Icc).measure_lt_top.ne
  apply (measureReal_mono inter_subset_right j).trans
  unfold U
  rw [Measure.volume_eq_prod,measureReal_prod_prod,volume_real_closedBall_R3 _ hr.le,
    mul_assoc,mul_comm (r^3)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le he _) (mul_nonneg
    unitBallVolumeR3_nonneg measureReal_nonneg)

theorem sum (P : Density T) (ht : 0 ≤ T) (h : Two P K) (m : IsClosed K)
    (R : ℝ) (hd : 0 < d) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
      ∀ a ∈ Icc 0 T, ∀ x v : R3, ‖((x,v):PhasePoint)‖ ≤ R → pre P (a,x) v ∈ K →
      ∀ p : ℝ, 0 < p → volume.real (localHit P a x v d p ε) ≤ C * cost p := by
  obtain ⟨ε,C,b,u,c,l⟩ := bound P ht h m R hd
  let B := unitBallVolumeR3 * volume.real (Icc 0 T)
  have bn : 0 ≤ B := mul_nonneg unitBallVolumeR3_nonneg measureReal_nonneg
  refine ⟨ε,B+2*C,b,by positivity,?_⟩
  intro a ha x v hx k p hp
  apply dyadic (Z:=fun r => volume.real (localHit P a x v d p r)) hp b u bn c (fun _ => core P a x v d p)
  intro α hα hu
  let I := localHit P a x v d p
  let H := I α ∩ {y | α/2 ≤ dist y.1 v}
  have i : I α = I (α/2) ∪ H := by
    apply Subset.antisymm
    · intro y hy
      rcases le_total (dist y.1 v) (α/2) with l|l
      · exact Or.inl ⟨hy.1,l,hy.2.2⟩
      · exact Or.inr ⟨hy,l⟩
    · refine union_subset (fun y hy => ⟨hy.1,?_,hy.2.2⟩) inter_subset_left
      exact (show dist y.1 v ≤ α/2 from hy.2.1).trans (half_le_self hα.le)
  have hm : MeasurableSet H := (compact_hit P _ _ _ _ _ _).measurableSet.inter
    (measurableSet_le measurable_const (measurable_fst.dist measurable_const))
  have hb : H ⊆ event P a x v d p ∩ band v α :=
    fun y hy => ⟨hy.1.1,hy.2,(show dist y.1 v ≤ α from hy.1.2.1).trans (by linarith)⟩
  change volume.real (I α) ≤ _
  rw [i]
  exact (measureReal_union_le ..).trans (add_le_add le_rfl
    (l _ ha _ _ hx k _ hα hu p hp.le _ hm hb))

end
end CoulombR12.Secants
