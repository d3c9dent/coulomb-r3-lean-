import CoulombR3.Section2.FiniteParticles
import CoulombR12.Classical.Density

/-! Symmetrization of a smooth test against the finite particle dynamics. The diagonal vanishes because K(0) vanishes. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FlightDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

open Particles (State diff)
variable {n : ℕ}

def gradV (φ : PhasePoint → ℝ) (z : PhasePoint) : R3 :=
  (InnerProductSpace.toDual ℝ R3).symm
    ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ R3 R3))

lemma eval_grad (φ : PhasePoint → ℝ) (z : PhasePoint) (v : R3) :
    ⟪gradV φ z,v⟫ = fderiv ℝ φ z (0,v) := by
  rw [← InnerProductSpace.toDual_apply_apply,gradV,LinearIsometryEquiv.apply_symm_apply]
  rfl

lemma symmetrize (X : State n) (A : Fin n → R3) :
    (∑ i, ⟪A i,∑ j, coulombK (diff X i j)⟫) =
      (1/2:ℝ) * ∑ i, ∑ j, ⟪coulombK (diff X i j),A i - A j⟫ := by
  let w (i j : Fin n) := ⟪A i,coulombK (diff X i j)⟫
  have e (i j : Fin n) :
      ⟪coulombK (diff X i j),A i-A j⟫ = w i j + w j i := by
    rw [real_inner_comm,inner_sub_left]
    unfold w
    rw [show diff X j i = -diff X i j from (neg_sub ..).symm,coulombK_neg,inner_neg_right,
      sub_eq_add_neg]
  simp only [inner_sum,e,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => w j i)]
  unfold w
  ring

/-- Differentiating the empirical weak observable for the uncut right-hand
side gives the velocity-gradient difference, including the exact factor. -/
theorem weak_motion {X : ℝ → State n} (h : HasDerivAt X (Particles.rhs (X t)) t)
    {φ : PhasePoint → ℝ} (d : Differentiable ℝ φ) :
    HasDerivAt (fun r => (n:ℝ)⁻¹ * ∑ i, φ (X r i))
      ((n:ℝ)⁻¹ * ∑ i, fderiv ℝ φ (X t i) ((X t i).2,0) +
       ((n:ℝ)⁻¹^2 / 2) * ∑ i, ∑ j, ⟪coulombK (diff (X t) i j),
         gradV φ (X t i) - gradV φ (X t j)⟫) t := by
  have q (i : Fin n) : HasDerivAt (fun r => φ (X r i))
      (fderiv ℝ φ (X t i) ((X t i).2,0) +
       (n:ℝ)⁻¹ * ⟪gradV φ (X t i),∑ j, coulombK (diff (X t) i j)⟫) t := by
    refine ((d _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp h i)).congr_deriv ?_
    rw [←real_inner_smul_right,eval_grad,←map_add]
    simp [Particles.rhs]
  refine ((HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => q i)).const_mul (n:ℝ)⁻¹).congr_deriv ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,
    symmetrize (X t) (fun i => gradV φ (X t i))]
  ring

/-- The dyadic count in the introduction is an arithmetic identity only. -/
lemma dyadic_count (n b : ℝ) (p : 0 < n) (q : 0 < b) :
    n*b^2 * ((n*b)⁻¹)^2 = n⁻¹ := by
  field_simp

end
end CoulombR12.FlightDetails
