import CoulombR12.Secants.Returns

/-! Continuity of the normalized shooting matrix on the closed time square. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RankTest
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
open Shooting Returns
open Exceptional (dPos)
variable {R p α : ℝ} {K : Set PhasePoint}

abbrev End3 := R3 →L[ℝ] R3

lemma dFlow_self (P : Density T) (ha : a ∈ Icc 0 T) (z : PhasePoint) :
    dFlow P a a z = ContinuousLinearMap.id ℝ _ := by
  rw [dFlow,show P.move a a = id from funext (P.move_self ha)]
  exact (hasFDerivAt_id _).fderiv

theorem B_self (P : Density T) (ha : a ∈ Icc 0 T) (z : PhasePoint) :
    blockB P a a z = 0 := by
  rw [blockB,dPos,dFlow_self P ha]
  rfl

theorem speed_self (P : Density T) (ha : a ∈ Icc 0 T) (z : PhasePoint) :
    speed P a a z = ContinuousLinearMap.id ℝ R3 := by
  rw [speed,dFlow_self P ha]
  rfl

variable {X : Type*} [TopologicalSpace X]

lemma speed_cont (P : Density T) (ht : 0 ≤ T) {a b : X → ℝ} {z : X → PhasePoint}
    (ca : Continuous a) (cb : Continuous b) (cz : Continuous z) :
    Continuous fun x => speed P (a x) (b x) (z x) := by
  apply continuous_clm_apply.mpr
  intro v
  exact (dFlow_cont P ht ca cb cz (continuous_const (y:=((0,v):PhasePoint)))).snd

theorem speed_integral (P : Density T) (ha : a ∈ Icc 0 T)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : PhasePoint) (ξ : R3) :
    blockB P a t z ξ - blockB P a s z ξ = ∫ u in s..t, speed P a u z ξ := by
  let l := ContinuousLinearMap.fst ℝ R3 R3
  have i : IntervalIntegrable (Shooting.change P a z (0,ξ)) volume s t := ((change_cont P ha z (0,ξ)).mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  have h := l.intervalIntegral_comp_comm (μ:=volume) i
  rw [← jacobi P ha hs ht,map_sub] at h
  exact h.symm

/-- B divided by the signed time difference, continuously filled in on the diagonal. -/
def matrix (P : Density T) (a b : ℝ) (z : PhasePoint) : End3 :=
  ∫ r in (0:ℝ)..1, speed P a ((b-a)*r+a) z

theorem matrix_cont (P : Density T) (ht : 0 ≤ T) {a b : X → ℝ} {z : X → PhasePoint}
    (ca : Continuous a) (cb : Continuous b) (cz : Continuous z) :
    Continuous fun x => matrix P (a x) (b x) (z x) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun x r => speed P (a x) ((b x-a x)*r+a x) (z x))
  exact speed_cont P ht (ca.comp continuous_fst)
    ((((cb.sub ca).comp continuous_fst).mul continuous_snd).add (ca.comp continuous_fst))
    (cz.comp continuous_fst)

theorem matrix_self (P : Density T) (ha : a ∈ Icc 0 T) (z : PhasePoint) :
    matrix P a a z = ContinuousLinearMap.id ℝ R3 := by
  simp [matrix,speed_self P ha]

theorem matrix_mul (P : Density T) (ha : a ∈ Icc 0 T)
    (hb : b ∈ Icc 0 T) (z : PhasePoint) : (b-a) • matrix P a b z = blockB P a b z := by
  have c : Continuous fun u => speed P a u z :=
    speed_cont P (ha.1.trans ha.2) continuous_const continuous_id continuous_const
  rw [matrix,intervalIntegral.smul_integral_comp_mul_add (fun u => speed P a u z),
    mul_zero,zero_add,mul_one,sub_add_cancel]
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.intervalIntegral_apply (c.intervalIntegrable _ _) v,
    ← speed_integral P ha ha hb,B_self P ha]
  simp

lemma matrix_eq (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (ne : b ≠ a) (z : PhasePoint) : matrix P a b z = (b-a)⁻¹ • blockB P a b z := by
  rw [← matrix_mul P ha hb,inv_smul_smul₀ (sub_ne_zero.mpr ne)]

end
end CoulombR12.RankTest
