import CoulombR12.Wide.Project

/-! The complete large-rank alternative, uniform in the target, the launch curve and the time interval. -/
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

def fee (T R : ℝ) := volume.real (supportBox (T+2*R+1)) * 108

lemma fee_nn (T R : ℝ) : 0 ≤ fee T R := by
  unfold fee
  positivity

lemma raw_volume (tn : 0 ≤ T) (rn : 0 ≤ R) (dn : 0 ≤ D)
    (pp : 0 < p) (pu : p ≤ 1) (ac : Accurate p (price P R D))
    (ex : ExactLine p (price P R D)) (hy : Approx P D p Y I) (ci : IsClosed I)
    (z : PhasePoint) (i k : Axis) :
    (launches T R).real (raw P Y R p I z i k) ≤ fee T R * p^(0.1:ℝ) := by
  have b := average (thick_closed P tn Y R p ci z i k).measurableSet
    (fun _ => thick_bound rn pu) i k (slice tn rn dn pp pu ac ex hy ci z i k)
  apply le_of_mul_le_mul_left _ pp
  refine (project_time tn rn pp pu ci P Y z i k).trans (b.trans ?_)
  rw [←mul_assoc,show (1.107:ℝ)=1+0.107 by norm_num,Real.rpow_add pp,Real.rpow_one]
  unfold fee
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Rank.mono pp pu (by norm_num : (0.1:ℝ) ≤ 0.107)) pp.le)
    (by positivity : 0 ≤ volume.real (supportBox (T+2*R+1)) * 108)).trans_eq (by ring)

/-- Lemma exception:rankbound for the second singular value of the full matrix.
No restriction on the lag, or lower bound on the length of I, is needed. -/
theorem rankbound (P : Density T) (tn : 0 ≤ T) (rn : 0 ≤ R) (dn : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (Y : Piece) (I : Set ℝ),
      IsClosed I → Approx P D p Y I → ∀ z : PhasePoint,
      (launches T R).real (high P Y R p I z) ≤ C * p^(0.1:ℝ) := by
  let F := fun _ : Axis × Axis => fee T R
  have n : 0 ≤ ∑ i, F i := Finset.sum_nonneg fun _ _ => fee_nn T R
  refine ⟨(∑ i, F i)+1,by positivity,?_⟩
  have h := price_nn P tn rn dn
  filter_upwards [accuracy h,exact_line h,selected P R,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with p ac ex pick q u Y I ci hy z
  have pp : 0 < p := q
  have pu : p ≤ 1 := (show p < 1 from u).le
  have sub : high P Y R p I z ⊆ ⋃ i : Axis × Axis, raw P Y R p I z i.1 i.2 := by
    rintro l ⟨s,g,a,b,c⟩
    obtain ⟨i,k,e⟩ := pick _ _ _ _ a.1 g.1 a.2.1 a.2.2.1 b c
    exact mem_iUnion.mpr ⟨(i,k),s,g,a,e⟩
  refine ((measureReal_mono sub).trans (measureReal_iUnion_fintype_le _)).trans
    ((Finset.sum_le_sum fun j _ => raw_volume tn rn dn pp pu ac ex hy ci z j.1 j.2).trans ?_)
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end
end CoulombR12.Wide
