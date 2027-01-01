import CoulombR12.Rectangular.Shared

/-! Retain the full exponent 0.39−κ−0.36 in the distance to the line and twice that exponent in its bounded tube volume. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.SharedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
open Exceptional Returns Rectangular
variable {T a b s t r c d R C p q M L D : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T} {l : Launch} {I J : Set ℝ} {K : Set PhasePoint}
  {Y Y' : Piece} {j j' u₁ u₂ : R3} {e : Site} {A B : Rectangular.Choice}
attribute [local irreducible] Density.move
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

def width (L : ℝ) := 2*(1+L)*(2*L*loss L)

theorem width_pos (h : 0 < L) : 0 < width L := by unfold width loss; positivity

theorem fixed_line (L : ℝ) (ln : 0 ≤ L) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (w w' : R3), PairComparison p L w w' →
      p^(0.36:ℝ) ≤ ‖w-w'‖ → ∃ t : ℝ, ‖w + t • (w-w')‖ ≤ width L*p^(0.029:ℝ) := by
  have d := scale_small (by norm_num : (0.001:ℝ) < 0.42) (6*L) zero_lt_one
  have a := scale_small (by norm_num : (0.36:ℝ) < 0.389) (2*(2*L*loss L)) zero_lt_one
  filter_upwards [d,a,self_mem_nhdsWithin,(gt_mem_nhds (show (0:ℝ) < 1 by norm_num) : Set.Iio (1:ℝ) ∈ 𝓝 0) |> mem_nhdsWithin_of_mem_nhds]
    with p pd pa pp pu w w' h sep
  have hp : 0 < p := pp
  have pu : p < 1 := pu
  obtain ⟨X,B,X',B',Q,j,j',g,k,hg,hj,hw,pj,y,z,s,t⟩ := h.data
  obtain ⟨f,hf,e⟩ := exists_dual_vector'' ℝ j
  obtain ⟨u,v⟩ := project_pair ln hp pu.le hf hg hj hw y z s t
  have r := approximate_dependence k e pj (by positivity) (y.velocity hf) (by positivity)
    (by linarith only [pd]) u v
  have eq : 2*L*(loss L*p^(0.39:ℝ))/p^(0.001:ℝ) = (2*L*loss L)*p^(0.389:ℝ) := by
    rw [←mul_assoc, mul_div_assoc,←Real.rpow_sub hp]; norm_num
  rw [eq] at r
  obtain ⟨x,q⟩ := near_line h.length sep (by positivity)
    (Real.rpow_le_one hp.le pu.le (by norm_num)) (by unfold loss; positivity)
    (by linarith only [pa]) r
  refine ⟨x,q.trans ?_⟩
  rw [←mul_assoc,mul_div_assoc,←Real.rpow_sub hp]
  unfold width
  norm_num

theorem tube (L : ℝ) (lp : 0 < L) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (S : Set R3) (R : ℝ) (u₁ u₂ : R3), p^(0.36:ℝ) ≤ ‖u₁-u₂‖ →
    (∀ v ∈ S, PairComparison p L (u₁-v) (u₂-v)) →
      (velocities R).real S ≤ ((L+2)*8*unitBallVolumeR3*(width L)^2)*p^(0.058:ℝ) := by
  have small := scale_small (by norm_num : (0:ℝ) < 0.029) (width L) zero_lt_one
  filter_upwards [fixed_line L lp.le,small,self_mem_nhdsWithin] with p line size pos S R u₁ u₂ sep data
  have hp : 0 < p := pos
  have rp := mul_pos (width_pos lp) (Real.rpow_pos_of_pos hp (0.029:ℝ))
  rw [Real.rpow_zero, one_mul] at size
  have ne := norm_pos_iff.mp ((Real.rpow_pos_of_pos hp _).trans_le sep)
  have loc (v : R3) (hv : v ∈ S) : ‖u₁-v‖ ≤ L ∧
      ∃ t : ℝ, ‖u₁-v+t • (u₁-u₂)‖ ≤ width L*p^(0.029:ℝ) := by
    have sub := line _ _ (data v hv)
    rw [sub_sub_sub_cancel_right] at sub
    exact ⟨(data v hv).length,sub sep⟩
  refine (tube_volume rp size.le lp.le ne loc).trans_eq ?_
  rw [mul_pow, ←Real.rpow_mul_natCast hp.le]
  norm_num
  ring

end
end CoulombR12.SharedDetails
