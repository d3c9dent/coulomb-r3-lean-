import CoulombR12.AngleDetails.Powers

/-! Combine the remote, inverse-square and averaged errors before passing to the limit. The width parameter is exactly Hν/(10h). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.AngleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k}
  {N Q θ A B C D c x y z t M T Tbar R L W ε d w U V : ℝ}
set_option synthInstance.maxSize 8192

variable (p : LocalTestParams)

theorem combined (np : 0 < N) (qp : 0 < Q) (lp : 0 ≤ Real.log N)
    (wp : 0 ≤ w) (dp : 0 ≤ D) (cp : 0 ≤ C) (bp : 0 ≤ B)
    (ww : w ≤ A * Real.log N * (N*Q^2))
    (cube : N^(3*p.nu) ≤ N*Q^3)
    (slow : x ≤ N^(-3*p.nu/2))
    (rem : y ≤ D * Real.log N * x / Q)
    (tail : z ≤ (B * (M^2)⁻¹ + C * Real.log N * R)*w + y)
    (wid : (M^2)⁻¹ ≤ 100 * N ^ (-(4*p.nu - 6*p.chi)))
    (rad : R ≤ N ^ (-(2/3+p.nu-3*p.chi))) :
    z ≤ loss p (100*B*A) (C*A) D N * (N^(1-4*p.chi)*Q^2) := by
  have re : y ≤ D * (Real.log N * N ^ (-(9*p.nu/2))) * (N*Q^2) := by
    apply rem.trans
    rw [div_le_iff₀ qp]
    refine (mul_le_mul_of_nonneg_left slow (by positivity : 0 ≤ D * Real.log N)).trans ?_
    have h := mul_le_mul_of_nonneg_left cube
      (by positivity : 0 ≤ D * Real.log N * N^(-(9*p.nu/2)))
    rw [mul_assoc (D * Real.log N),←Real.rpow_add np,show -(9*p.nu/2)+3*p.nu = -3*p.nu/2 by ring] at h
    exact h.trans_eq (by ring)
  apply tail.trans
  rw [← identity p np, add_mul _ _ (N*Q^2)]
  refine add_le_add ?_ re
  have d := add_le_add (mul_le_mul_of_nonneg_left wid bp)
    (mul_le_mul_of_nonneg_left rad (mul_nonneg cp lp))
  exact (mul_le_mul d ww wp (by positivity)).trans_eq (by ring)

theorem width (np : 0 < N) (hp : 0 < x) (large : 10 * N ^ (-(2*p.nu - 3*p.chi)) ≤ 1)
    (w : x ≤ N ^ (-3*p.nu + 3*p.chi)) :
    let M := (N ^ (-p.nu)/10)/x
    1 ≤ M ∧ (M^2)⁻¹ ≤ 100 * N ^ (-(4*p.nu - 6*p.chi)) := by
  let M := (N ^ (-p.nu)/10)/x
  have mp : 0 < M := by unfold M; positivity
  have inv : M⁻¹ ≤ 10 * N ^ (-(2*p.nu - 3*p.chi)) := by
    unfold M
    rw [inv_div]
    refine (div_le_div_of_nonneg_right w (by positivity : 0 ≤ N ^ (-p.nu)/10)).trans_eq ?_
    rw [div_div_eq_mul_div, div_eq_mul_inv,←Real.rpow_neg np.le,mul_comm _ (10:ℝ),
      mul_assoc,←Real.rpow_add np]
    congr 2
    ring
  refine ⟨(inv_le_one₀ mp).mp (inv.trans large),?_⟩
  rw [←inv_pow]
  refine (pow_le_pow_left₀ (inv_pos.mpr mp).le inv 2).trans_eq ?_
  rw [mul_pow,show (10:ℝ)^2 = 100 by norm_num]
  congr 1
  rw [←Real.rpow_natCast,←Real.rpow_mul np.le]
  congr 1
  norm_num
  ring

end
end CoulombR12.AngleDetails
