import CoulombR12.SharedDetails.Meeting
import CoulombR12.SharedDetails.Line

/-! For two admissible interval choices, the short-time branch costs p^0.01 and the separated branch has the stronger tube exponent 0.058. -/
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

theorem short (ha : l.1 ∈ Icc 0 T) (hp : 0 < p) (hu : p ≤ 1) (dn : 0 ≤ D)
    (hd : p ≤ d/2) (m : MeasurableSet K) (fa : fitsPart P D p A.1 A.2)
    (low : localDensity P K R (d/2) (radius P R D p) l ≤ p^(1.98:ℝ))
    (n : ¬Apart P K R d D p J l u₁ u₂ A B) :
    (velocities R).real (overlap P K R d D p J l u₁ u₂ A B) ≤ 5*p^(0.01:ℝ) := by
  let S := overlap P K R d D p J l u₁ u₂ A B
  rcases S.eq_empty_or_nonempty with emp|⟨v,hv⟩
  · change (velocities R).real S ≤ _
    rw [emp,measureReal_empty]
    positivity
  obtain ⟨s,y⟩ := member.mp hv.1
  obtain ⟨t,z⟩ := member.mp hv.2
  refine spread_short (b:=s) (curves_trace dn fa.2.bounds.2) m ha hp hu hd ?_ low
  intro w hw
  obtain ⟨u,y'⟩ := member.mp hw.1
  obtain ⟨r,z'⟩ := member.mp hw.2
  have e : |u-s| < p^(0.04:ℝ) := lt_of_not_ge fun q =>
    n ⟨s,⟨v,t,y,z⟩,u,⟨w,r,y',z'⟩,q⟩
  obtain ⟨i,j⟩ := abs_lt.mp e
  exact ⟨u,y'.1.1,⟨by linarith,by linarith⟩,y'.2.2.2.1⟩

def volumeCost (L : ℝ) := (L+2)*8*unitBallVolumeR3*(width L)^2

theorem alternatives (P : Density T) (R D : ℝ) (dn : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p : ℝ in 𝓝[>] 0,
    ∀ (d : ℝ), p ≤ d/2 → ∀ K : Set PhasePoint, MeasurableSet K →
    ∀ J, Short P J → ∀ l : Launch, l.1 ∈ Icc 0 T →
    localDensity P K R (d/2) (radius P R D p) l ≤ p^(1.98:ℝ) →
    ∀ (u₁ u₂ : R3), ‖u₁‖ ≤ R → ‖u₂‖ ≤ R → p^(0.36:ℝ) ≤ dist u₁ u₂ →
    ∀ A B : Rectangular.Choice, fitsPart P D p A.1 A.2 → fitsPart P D p B.1 B.2 →
    let S := overlap P K R d D p J l u₁ u₂ A B
    (velocities R).real S ≤ (5+C)*p^(0.01:ℝ) ∧
    (Apart P K R d D p J l u₁ u₂ A B → (velocities R).real S ≤ C*p^(0.058:ℝ)) := by
  obtain ⟨L,lim,bound⟩ := enlarged P R D
  have lp := (growth_pos _).trans_le lim.flow
  have cn : 0 ≤ volumeCost L := by
    have := unitBallVolumeR3_nonneg
    unfold volumeCost
    positivity
  have m := scale_small (by norm_num : (0.42:ℝ) < 0.43) (4*cap P R D) zero_lt_one
  refine ⟨volumeCost L,cn,?_⟩
  filter_upwards [tube L lp,m,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with p f small pos up d hd K k J j l hl low
    u₁ u₂ a b sep A B fa fb
  have pp : 0 < p := pos
  have pu : p < 1 := up
  have small' : 4*cap P R D*p^(0.43:ℝ) ≤ p^(0.42:ℝ) := by linarith only [small]
  have far (h : Apart P K R d D p J l u₁ u₂ A B) :
      (velocities R).real (overlap P K R d D p J l u₁ u₂ A B) ≤ volumeCost L*p^(0.058:ℝ) := by
    rw [dist_eq_norm] at sep
    exact f _ _ _ _ sep (fun _ hv => compare lim bound hl j pp pu.le dn fa fb a b small' h hv)
  refine ⟨?_,far⟩
  by_cases h : Apart P K R d D p J l u₁ u₂ A B
  · exact (far h).trans (mul_le_mul (le_add_of_nonneg_left (by norm_num))
      (Real.rpow_le_rpow_of_exponent_ge pp pu.le (by norm_num)) (by positivity) (by positivity))
  · exact (short hl pp pu.le dn hd k fa low h).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right cn) (by positivity))

end
end CoulombR12.SharedDetails
