import CoulombR12.Rectangular.Basis

/-! Uniform rank-one approximation and the two-column minors in the small-singular-value regime. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Rectangular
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

variable {A : Matrix} {h k : Five} {f : R3 →L[ℝ] ℝ}

theorem first (A : Matrix) (h : Five) :
    ∃ a : ℝ, |a| ≤ ‖h‖ ∧ dist (A h) (a • A (basis A 0)) ≤ sigma A 1 * ‖h‖ := by
  let u := basis A 0
  have e : ‖u‖ = 1 := (basis A).norm_eq_one _
  let a := ⟪u,h⟫
  have ha : |a| ≤ ‖h‖ := by simpa only [e,one_mul] using (abs_real_inner_le_norm u h)
  have hu : ⟪basis A 0,h - a • u⟫ = 0 := by
    change ⟪u,_⟫ = 0
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,e,one_pow,mul_one]
    exact sub_self _
  have hs : ‖h - a • u‖ ≤ ‖h‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm u h,norm_smul,
      Real.norm_eq_abs,e,mul_one,sq_abs]
    change ‖h‖ ^ 2 - 2 * (a * a) + a ^ 2 ≤ _
    nlinarith [sq_nonneg a]
  refine ⟨a,ha,?_⟩
  rw [dist_eq_norm,← map_smul,← map_sub]
  exact (small_plane A hu).trans (mul_le_mul_of_nonneg_left hs (nn A 1))

lemma parallel (f : R3 →L[ℝ] ℝ) (x : R3) (a b : ℝ) :
    minor f (a • x) (b • x) = 0 := by
  simp only [minor_apply,map_smul,smul_eq_mul,smul_smul]
  rw [mul_comm a (f x),sub_self,smul_zero]

theorem pair_minor (hf : ‖f‖ ≤ 1) (hh : ‖h‖ ≤ 1) (hk : ‖k‖ ≤ 1)
    (m : ∀ v : Five, ‖v‖ ≤ 1 → ‖A v‖ ≤ L) :
    ‖minor f (A h) (A k)‖ ≤ 4*L*sigma A 1 := by
  obtain ⟨a,b,d⟩ := first A h
  obtain ⟨a',_,d'⟩ := first A k
  have y : ‖a • A (basis A 0)‖ ≤ L := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (b.trans hh)).trans
      (m _ (basis A |>.norm_eq_one 0).le)
  have n : 0 ≤ L := (norm_nonneg _).trans (m _ hk)
  have dx := d.trans (mul_le_of_le_one_right (nn A 1) hh)
  have dy := d'.trans (mul_le_of_le_one_right (nn A 1) hk)
  have u := minor_move hf (A h) (A k) (a • A (basis A 0)) (a' • A (basis A 0))
  rw [parallel,norm_zero,zero_add] at u
  refine u.trans ?_
  calc
    _ ≤ 2*sigma A 1*L + 2*L*sigma A 1 := by
      have := nn A 1
      gcongr
      exact m _ hk
    _ = _ := by ring

end
end CoulombR12.Rectangular
