import CoulombR12.Singular.Planes

/-! A flight launched sufficiently far in phase space spends little time in any fixed ball. -/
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

lemma diff (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) : |t-s| ≤ T :=
  abs_le.mpr ⟨by linarith [hs.2,ht.1],by linarith [ht.2,hs.1]⟩

lemma free (P : Density T) (ha : a ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    ‖((P.move a t z).1-(P.move a s z).1) - (t-s) • z.2‖ ≤ P.M*T*|t-s| := by
  rw [P.pos_step ha hs ht,← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub ((P.curve_cont a z).snd.intervalIntegrable _ _)
      intervalIntegrable_const]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  have k := uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr)
  rw [← dist_eq_norm]
  exact (P.vel_dist ha k z).trans (mul_le_mul_of_nonneg_left (diff ha k) P.m_nonneg)

def limit (P : Density T) (R δ : ℝ) :=
  let V := P.M*T+2*R/δ
  max (R+(V+P.M*T)*T) V

theorem two (ha : a ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (dp : 0 < δ)
    (x : ‖(P.move a s z).1‖ ≤ R) (y : ‖(P.move a t z).1‖ ≤ R)
    (d : δ ≤ |t-s|) : ‖z‖ ≤ limit P R δ := by
  have h := free P ha hs ht z
  rw [norm_sub_rev] at h
  have j := norm_le_norm_sub_add ((t-s) • z.2) ((P.move a t z).1-(P.move a s z).1)
  rw [norm_smul,Real.norm_eq_abs] at j
  have r := (norm_nonneg _).trans x
  have l : ‖z.2‖ ≤ P.M*T+2*R/δ := by
    rw [← sub_le_iff_le_add',le_div_iff₀ dp]
    by_cases k : 0 ≤ ‖z.2‖ - P.M*T
    · linarith only [mul_le_mul_of_nonneg_left d k,h,j,
        (norm_sub_le _ _).trans (add_le_add y x)]
    exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp k).le dp.le).trans (by positivity)
  have i := P.pos_dist ha hs ha (z:=z) l
  rw [P.move_self ha,dist_eq_norm] at i
  have n := ha.1.trans ha.2
  rw [Prod.norm_def,limit]
  apply max_le_max _ l
  linarith only [norm_le_norm_sub_add z.1 (P.move a s z).1,x,i,
    mul_le_mul_of_nonneg_left (diff hs ha)
      (add_nonneg ((norm_nonneg _).trans l) (mul_nonneg P.m_nonneg n))]

theorem short (P : Density T) (ha : a ∈ Icc 0 T)
    (dp : 0 < δ) (h : limit P R δ < ‖z‖) :
    ∃ s : ℝ, ∀ t ∈ Icc 0 T, ‖(P.move a t z).1‖ ≤ R → t ∈ Icc (s-δ) (s+δ) := by
  by_cases k : ∃ t ∈ Icc 0 T, ‖(P.move a t z).1‖ ≤ R
  · obtain ⟨s,hs,x⟩ := k
    refine ⟨s,?_⟩
    intro t ht y
    have g := abs_lt.mp (lt_of_not_ge fun e => h.not_ge (two ha hs ht dp x y e))
    exact ⟨by linarith [g.1],by linarith [g.2]⟩
  exact ⟨0,fun t ht y => False.elim (k ⟨t,ht,y⟩)⟩

end
end CoulombR12.Escape
