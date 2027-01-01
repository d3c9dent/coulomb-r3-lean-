import CoulombR12.Directional.Quotient
import CoulombR12.ContactTube.Arc

/-! The interval H¹₀ tests in both representations, with the original endpoint values. All identities for the time derivative are almost everywhere. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.DirichletDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped Interval RealInnerProductSpace
open Directional
variable {a b t T : ℝ} {y u : ℝ → R3} {P : Density T} {Q : Tower.First T}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
attribute [local irreducible] Density.J selfField

/-- The vector primitive inherits absolute continuity from the scalar
primitive of the norm by the triangle inequality on each subinterval. -/
theorem ac (i : IntervalIntegrable u volume 0 T) :
    AbsolutelyContinuousOnInterval (path u) 0 T := by
  have scalar := i.norm.absolutelyContinuousOnInterval_intervalIntegral
    (c:=0) left_mem_uIcc
  rw [absolutelyContinuousOnInterval_iff] at scalar ⊢
  have cut (t : ℝ) (ht : t ∈ uIcc 0 T) : IntervalIntegrable u volume 0 t :=
    i.mono_set (uIcc_subset_uIcc_left ht)
  intro ε hp
  obtain ⟨δ,dp,h⟩ := scalar ε hp
  refine ⟨δ,dp,fun E he cost => lt_of_le_of_lt ?_ (h E he cost)⟩
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨l,r⟩ := he.1 j hj
  rw [dist_eq_norm,Real.dist_eq,path,path,
    intervalIntegral.integral_interval_sub_left (cut _ l) (cut _ r),
    intervalIntegral.integral_interval_sub_left (cut _ l).norm (cut _ r).norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

theorem derivative (i : IntervalIntegrable u volume 0 T) (tn : 0 ≤ T) :
    deriv (path u) =ᵐ[volume.restrict (Icc 0 T)] u := by
  rw [←uIcc_of_le tn]
  filter_upwards [ae_restrict_of_ae i.ae_hasDerivAt_integral,ae_restrict_mem measurableSet_uIcc]
    with t h ht
  exact (h ht 0 left_mem_uIcc).deriv

/-- Absolutely continuous representative, zero trace at both ends. -/
def Dirichlet (T : ℝ) (y : ℝ → R3) : Prop :=
  AbsolutelyContinuousOnInterval y 0 T ∧ y 0 = 0 ∧ y T = 0 ∧
    MemLp (deriv y) 2 (volume.restrict (Icc 0 T))

theorem primitive (tn : 0 ≤ T) (h : Trial u T) : Dirichlet T (path u) :=
  ⟨ac h.int,origin _,h.trace,((trial_iff tn).mp h).1.ae_eq (derivative h.int tn).symm⟩

theorem reconstruct (tn : 0 ≤ T) (h : Dirichlet T y) :
    Trial (deriv y) T ∧ EqOn (path (deriv y)) y (Icc 0 T) := by
  have eq (t : ℝ) (ht : t ∈ Icc 0 T) : path (deriv y) t = y t := by
    rw [path,← (ContactTube.increment h.1 (left_mem_Icc.mpr tn) ht).2,h.2.1,sub_zero]
  exact ⟨(trial_iff tn).mpr ⟨h.2.2.2,(eq T (right_mem_Icc.mpr tn)).trans h.2.2.1⟩,
    fun t ht => eq t ht⟩

end
end CoulombR12.DirichletDetails
