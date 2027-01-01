import CoulombR12.UnmarkedTable.Alarms
import CoulombR12.Marks.Scale

/-! Both dates are attained on the physical prefix with the original lag. The upper radius is twice R_Q N^(j/2). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.UnmarkedTable
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {N a b x y z v u w τ ξ δ j h r B L K C β ψ : ℝ}

open Passages Passages.Angles
variable {Q t s ℓ : ℝ} {f : ℝ → ℝ}
    {n : ℕ} {P : GroupSystem n} {e : LocalEdge P}

lemma radius (np : 0 < N) (qp : 0 < Q) (rp : 0 < r)
    (h : N^(-j) ≤ 2 * (N*r^2*Q)⁻¹) :
    r ≤ 2 * Marks.wide N (j/2) Q := by
  rw [Real.rpow_neg np.le,←div_eq_mul_inv,inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)] at h
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (Marks.wide_pos np qp).le)
  rw [mul_pow,Marks.wide,mul_pow,radius_sq np qp,←Real.rpow_mul_natCast np.le,
    show j/2*(↑(2:ℕ):ℝ) = j by push_cast;ring]
  apply le_of_mul_le_mul_left _ (mul_pos np qp)
  rw [show N*Q*(2^2*((N*Q)⁻¹*N^j)) = 4*N^j by field_simp;ring]
  linarith [Real.rpow_pos_of_pos np j]

def Pair (e : LocalEdge P) (ℓ R : ℝ) : Prop :=
  ∃ t ∈ Icc 0 P.t₁, ∃ u ∈ Icc 0 P.t₁, ℓ ≤ |t-u| ∧
    P.r e.left e.right t ≤ R ∧ P.r e.left e.right u ≤ R

lemma pair (h0 : P.t₀ = 0) (h : P.N^(-j) ≤ 2 * secondary e ℓ) :
    Pair e ℓ (2*Marks.wide P.N (j/2) e.initialScale) := by
  have l := Marks.trace h0 e
  have sp : 0 < secondary e ℓ := by linarith [Real.rpow_pos_of_pos P.hN (-j)]
  obtain ⟨t,ht,u,hu,b,eq⟩ := l.attained sp
  rw [show secondary e ℓ = _ from eq.symm] at h
  exact ⟨t,ht,u,hu,b,radius P.hN l.speed (l.pos t ht)
    (h.trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num))),
    radius P.hN l.speed (l.pos u hu)
      (h.trans (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num)))⟩

end
end CoulombR12.UnmarkedTable
