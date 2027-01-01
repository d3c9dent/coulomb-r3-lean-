import CoulombR12.Mixed.Powers

/-! Consequences of the stopped secondary bound. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Mixed
open CoulombR3.Section2.Repeat
variable {N K c s u v p Q τ a b L C I I' : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}
variable {ψ H A D x y : ℝ} {p₀ : LocalTestParams}

namespace Scale
variable (S : Scale p₀ A H ψ C N)
include S

theorem one : 1 ≤ N := by linarith [S.old.three]
theorem pos : 0 < N := zero_lt_one.trans_le S.one
theorem zp : 0 < z p₀ N := Real.rpow_pos_of_pos S.pos _
theorem zu : z p₀ N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos S.one (by linarith [p₀.chi_pos])
theorem cp : 0 < C := zero_lt_one.trans_le S.big

theorem secondary (h : D ≤ N^(-ψ/40)) :
    C*D ≤ z p₀ N ∧ D ≤ (z p₀ N)^2 ∧ C^2 * D ≤ (z p₀ N)^4 := by
  have e := S.big
  have x := S.zp
  have y := S.zu
  have a : C * D ≤ z p₀ N :=
    (mul_le_mul_of_nonneg_left h S.cp.le).trans (S.low.trans
      (mul_le_of_le_one_left x.le (pow_le_one₀ (Real.rpow_pos_of_pos S.pos _).le
        (Real.rpow_le_one_of_one_le_of_nonpos S.one (by linarith [p₀.hnu_pos])))))
  have b := (mul_le_mul_of_nonneg_left h (sq_nonneg C)).trans S.root
  have d := h.trans ((le_mul_of_one_le_left (Real.rpow_pos_of_pos S.pos _).le
    (one_le_pow₀ (n := 2) e)).trans S.root)
  exact ⟨a,d.trans (pow_le_pow_of_le_one x.le y (by decide)),b⟩

theorem small_tail (hq : 0 < Q) (fl : N ^ (-(1/3:ℝ)) ≤ Q)
    (dn : 0 ≤ D) (h : D ≤ N^(-ψ/40)) :
    C * Passages.radius N Q * Real.sqrt D ≤ (z p₀ N)^2*Q := by
  have hp := S.pos
  have l : 1 ≤ effective N Q := by
    have t := Angles.cube (ν:=0) hp (by simpa using fl : N ^ (-(1/3:ℝ)+0) ≤ Q)
    simpa [effective] using t
  have r : Passages.radius N Q ≤ Q := by
    rw [radius_res hp hq]
    exact div_le_self hq.le (Real.one_le_sqrt.mpr l)
  have b : C * Real.sqrt D ≤ z p₀ N ^ 2 := by
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [mul_pow,Real.sq_sqrt dn,← pow_mul]
    exact (S.secondary h).2.2
  rw [mul_right_comm]
  exact mul_le_mul b r (by unfold Passages.radius; positivity) (sq_nonneg _)

theorem product (f : x ≤ N^(-4*(ψ/1000))) (g : y ≤ N^(ψ/1000))
    (xn : 0 ≤ x) (yn : 0 ≤ y) : x*y ≤ ((z p₀ N)^2)^2 := by
  have n := S.pos
  refine (mul_le_mul f g yn (xn.trans f)).trans ?_
  unfold z
  rw [← Real.rpow_add n,← Real.rpow_mul_natCast n.le,← Real.rpow_mul_natCast n.le]
  apply Real.rpow_le_rpow_of_exponent_le S.one
  unfold LocalTestParams.chi
  norm_num
  linarith [S.fine.fine,S.fine.pos]

omit S in
theorem min_of_product {a b t : ℝ} (t₀ : 0 ≤ t) (p : a*b ≤ t^2) :
    min a b ≤ t := by
  by_contra hn
  have h := lt_min_iff.mp (lt_of_not_ge hn)
  nlinarith [mul_lt_mul_of_pos_right h.1 (lt_of_le_of_lt t₀ h.2),
    mul_le_mul_of_nonneg_left h.2.le t₀]

end Scale
end Passages.Mixed
end
end CoulombR12
