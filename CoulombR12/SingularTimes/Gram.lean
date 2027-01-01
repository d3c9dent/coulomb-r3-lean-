import CoulombR12.Singular.Planes

/-! The four-vector obstruction used in the short-interval argument of Section 3. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingularTimes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval
open Singular (Mat sigma basis)
variable {a b c d q r s t L H C K T δ : ℝ} {x y u v : R3} {J E : Set ℝ}
  {B V : ℝ → Mat}
set_option synthInstance.maxSize 8192

/-- Strict diagonal dominance via a coefficient of maximal absolute value.
This statement applies to any four vectors with the stated Gram bounds. -/
theorem no_four (f : Fin 4 → R3) (p : 0 < q)
    (diag : ∀ i, 4*q ≤ ‖f i‖^2)
    (off : ∀ i j, i ≠ j → |⟪f i,f j⟫| ≤ q) : False := by
  have lin : LinearIndependent ℝ f := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro w hw i
    obtain ⟨k,hk,top⟩ := Finset.exists_max_image Finset.univ (fun m => |w m|)
      Finset.univ_nonempty
    by_contra hi
    have pos := (abs_pos.mpr hi).trans_le (top i (Finset.mem_univ _))
    let g (j : Fin 4) := w j * ⟪f j,f k⟫
    have eq : ∑ j, g j = 0 := by
      unfold g
      simp_rw [←real_inner_smul_left]
      rw [←sum_inner,hw,inner_zero_left]
    have e : |g k| = |∑ j ∈ Finset.univ.erase k, g j| := by
      rw [← Finset.add_sum_erase _ g hk] at eq
      rw [eq_neg_of_add_eq_zero_left eq,abs_neg]
    have upper : |g k| ≤ 3 * (|w k| *q) := by
      rw [e]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      have h := Finset.sum_le_sum (s:=Finset.univ.erase k)
        (f:=fun j => |g j|) (g:=fun _ => |w k| *q) (by
          intro j hj
          unfold g
          rw [abs_mul]
          exact mul_le_mul (top j (Finset.mem_univ _)) (off j k (Finset.mem_erase.mp hj).1)
            (abs_nonneg _) (abs_nonneg _))
      exact h.trans_eq (by simp [Finset.card_erase_of_mem hk])
    unfold g at upper
    rw [abs_mul,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg ‖f k‖)] at upper
    linarith only [upper,mul_pos pos p,mul_le_mul_of_nonneg_left (diag k) pos.le]
  have dim := lin.fintype_card_le_finrank
  rw [Fintype.card_fin,Singular.dim] at dim
  omega

end
end CoulombR12.SingularTimes
