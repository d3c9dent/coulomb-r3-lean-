import CoulombR12.Dependence.Field

/-! Uniform and Lipschitz estimates for the source along characteristics. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Dependence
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
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
variable {D : C11.Datum} {Q : Density S} {y₀ w₀ : PhasePoint} {θ : ℝ → ℝ}
  {B K H U A : ℝ}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

lemma embed (x : R3) : ‖((0,x) : PhasePoint)‖ = ‖x‖ := by
  rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]

lemma Close.bound (h : Close P Q s ε) (j : s ∈ Icc 0 T) (z : PhasePoint) :
    ‖defect P Q s z‖ ≤ P.cf * ε := by
  refine ((P.phaseD s z).le_of_opNorm_le (P.derivBound _ j z) _).trans ?_
  rw [embed]
  exact mul_le_mul_of_nonneg_left (h.value _) P.hcf.le

lemma Close.difference (h : Close P Q s ε) (i : s ∈ Icc 0 S)
    (j : s ∈ Icc 0 T) (z w : PhasePoint) :
    ‖defect P Q s z - defect P Q s w‖ ≤ 2*P.cf*ε*‖z-w‖ := by
  let A := P.phaseD s z
  let B := P.phaseD s w
  let u : PhasePoint := (0,field P Q s z.1)
  let v : PhasePoint := (0,field P Q s w.1)
  have e : 0 ≤ ε := (norm_nonneg _).trans (h.value 0)
  have g : ‖u-v‖ ≤ ε * ‖z-w‖ := by
    have m : u-v = ((0,field P Q s z.1 - field P Q s w.1) : PhasePoint) := by
      simp [u,v,Prod.mk_sub_mk]
    rw [m,embed]
    exact (h.lip i j _ _).trans (mul_le_mul_of_nonneg_left (norm_fst_le (z-w)) e)
  have k : A u - B v = A (u-v) + (A-B) v := by
    change A u - B v = A (u-v) + (A v - B v)
    rw [map_sub]; abel
  change ‖A u - B v‖ ≤ _
  rw [k]
  refine (norm_add_le ..).trans ((add_le_add
    ((A.le_of_opNorm_le (P.derivBound s j z) _).trans (mul_le_mul_of_nonneg_left g P.hcf.le))
    (((A-B).le_of_opNorm_le (P.phaseLip s j z w) v).trans ?_)).trans_eq
    (show P.cf*(ε*‖z-w‖) + P.cf*‖z-w‖*ε = _ by ring))
  exact mul_le_mul_of_nonneg_left ((embed _).trans_le (h.value w.1))
    (mul_nonneg P.hcf.le (norm_nonneg _))

end
end CoulombR12.Dependence
