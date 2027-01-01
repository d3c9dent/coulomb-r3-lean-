import CoulombR12.Escape.Compact

/-! An interval with a negative directional quotient but a uniform second singular value. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Escape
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
open Returns (growth growth_pos)
open Exceptional (blockB)
open Shooting (speed)
open RankTest (matrix)
attribute [local irreducible] Density.J
set_option synthInstance.maxSize 8192

open Critical (Gap)
open Singular (sigma)

def Margin (P : Density T) (S c : ℝ) :=
  ∀ a ∈ Icc 0 S, ∀ b ∈ Icc 0 S, a ≤ b →
    ∀ z : PhasePoint, c ≤ sigma (matrix P a b z) 1

theorem beyond (P : Density T) (sp : 0 < S) (sT : S ≤ T)
    (h : Gap P) (q : Directional.Nonnegative P S) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ s : ℝ, s ≤ T → s ≤ S+ε → Margin P s c := by
  let I := ContinuousLinearMap.id ℝ R3
  have j : 0 < sigma I 1 := (Singular.positive I).mpr
    (by unfold I;rw [RankTest.id_rank];decide)
  obtain ⟨R,r,k⟩ := uniform P (sp.le.trans sT) (half_pos j)
  obtain ⟨ε,c,e,g,m⟩ := compact_beyond P sp sT h q r
  refine ⟨ε,min c (sigma I 1/2),e,lt_min g (half_pos j),?_⟩
  intro s st u a ha b hb l z
  have n := Icc_subset_Icc_right st ha
  have p := Icc_subset_Icc_right st hb
  rcases le_or_gt ‖z‖ R with t|t
  · exact (min_le_left ..).trans (m ((a,b),z) ⟨⟨⟨n,p⟩,l⟩,mem_closedBall_zero_iff.mpr t⟩
      (hb.2.trans u))
  have f := (Singular.lipschitz (matrix P a b z) I).trans (k a n b p l z t)
  exact (min_le_right ..).trans (by linarith [(abs_le.mp f).1])

theorem cross (P : Density T) (ht : 0 < T) (h : Gap P) (q : Directional.Negative P T) :
    ∃ S : ℝ, 0 < S ∧ S ≤ T ∧ Directional.constant P S < 0 ∧
      ∃ c : ℝ, 0 < c ∧ Margin P S c := by
  obtain ⟨i,j,u,l⟩ := Critical.threshold P ht q
  obtain ⟨ε,c,e,g,m⟩ := beyond P i j.le h u
  obtain ⟨s,⟨sp,sT,w⟩,v⟩ := l _ (lt_add_of_pos_right _ e)
  exact ⟨s,sp,sT,(Directional.negative_iff P sp.le sT).mpr w,c,g,m _ sT v.le⟩

end
end CoulombR12.Escape
