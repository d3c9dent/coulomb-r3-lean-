import CoulombR12.Exceptional.Derivative

/-! The projected ellipticity inequality in exception:ellipt from the actual inverse derivative. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ProjectionLower
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace
open Exceptional Returns
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right adjoint_comp)
variable {T a t L : ℝ} {A B P : R3 →L[ℝ] R3} {Q : R3 →L[ℝ] PhasePoint}

/-- AA* + BB* is bounded below by the reciprocal square of the
right-inverse norm, with a factor two for the product max norm. -/
theorem lower (h : SplitDerivative A B Q L) (lp : 0 < L) (z : R3) :
    (1/(2*L^2))*‖z‖^2 ≤ ‖adjoint A z‖^2 + ‖adjoint B z‖^2 := by
  by_cases q : z = 0
  · simp [q]
  have zp := norm_pos_iff.mpr q
  have e := h.bound z
  rw [Prod.norm_def] at e
  have u := (max_le_iff.mp e).1
  have v := (max_le_iff.mp e).2
  have b : ‖z‖*‖z‖ ≤ (L*(‖adjoint A z‖+‖adjoint B z‖))*‖z‖ := by
    calc
      _ = ⟪z,A (Q z).1 + B (Q z).2⟫ := by
        rw [h.identity,real_inner_self_eq_norm_sq,pow_two]
      _ = ⟪adjoint A z,(Q z).1⟫ + ⟪adjoint B z,(Q z).2⟫ := by
        rw [inner_add_right,adjoint_inner_left,adjoint_inner_left]
      _ ≤ ‖adjoint A z‖*(L*‖z‖)+‖adjoint B z‖*(L*‖z‖) := by
        exact add_le_add ((abs_le.mp (abs_real_inner_le_norm ..)).2.trans
          (mul_le_mul_of_nonneg_left u (norm_nonneg _)))
          ((abs_le.mp (abs_real_inner_le_norm ..)).2.trans
          (mul_le_mul_of_nonneg_left v (norm_nonneg _)))
      _ = _ := by ring
  have d := pow_le_pow_left₀ (norm_nonneg z) (le_of_mul_le_mul_right b zp) 2
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  nlinarith only [d,sq_nonneg (L * (‖adjoint A z‖ - ‖adjoint B z‖))]

/-- Projected inequality in quadratic-form notation. The projection is
orthogonal. The estimate in the middle keeps the full operator norm. -/
theorem projected (h : SplitDerivative A B Q L) (lp : 0 < L)
    (self : adjoint P = P) (idem : ∀ z, P (P z) = P z) (z : R3) :
    (1/(2*L^2)-‖P.comp B‖^2)*⟪z,P z⟫ ≤ ⟪z,P (A (adjoint A (P z)))⟫ := by
  have b := lower h lp (P z)
  have f := (adjoint (P.comp B)).le_opNorm (P z)
  rw [LinearIsometryEquiv.norm_map,adjoint_comp,self,ContinuousLinearMap.comp_apply,idem] at f
  have u : ⟪z,P z⟫ = ‖P z‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← self,adjoint_inner_left,self,idem]
  have v : ⟪z,P (A (adjoint A (P z)))⟫ = ‖adjoint A (P z)‖^2 := by
    rw [← adjoint_inner_left,self,← adjoint_inner_left,real_inner_self_eq_norm_sq]
  rw [u,v]
  nlinarith only [b,pow_le_pow_left₀ (norm_nonneg _) f 2]

end
end CoulombR12.ProjectionLower
