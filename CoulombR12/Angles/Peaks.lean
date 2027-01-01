import CoulombR12.Passages.Weights
import CoulombR12.Passages.Scale
import CoulombR3.Section2.LocalAngular

/-! The deflection threshold forces a large primary peak at high
initial speed. Separate the deterministic use of the stopping tests. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages
namespace Angles
open Profile
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k} {F : Profile P i j}
  {T Tbar A₀ C c Cq L Θ R ℓ N Q ν χ : ℝ}


def Guard (F : Profile P i j) (ν : ℝ) :=
  P.N ^ (2 * ν) < F.Dscale → F.ss ≤ P.N ^ (-3 * ν / 2)

theorem guard_of_cases (marked : Prop) {v : ℝ} (n : 1 ≤ P.N) (h : 30*ν ≤ v)
    (on_mark : marked → P.N ^ (2 * ν) < F.Dscale → F.ss ≤ P.N ^ (-3 * ν / 2))
    (off_mark : ¬ marked → F.ss ≤ P.N ^ (-v/20)) : Guard F ν := by
  by_cases e : marked
  · exact on_mark e
  · exact fun _ => (off_mark e).trans (Real.rpow_le_rpow_of_exponent_le n (by linarith))

theorem cube (n : 0 < N) (q : N ^ (-(1/3:ℝ)+ν) ≤ Q) :
    N ^ (3*ν) ≤ N*Q^3 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_pos_of_pos n _).le q 3) n.le)
  rw [← Real.rpow_natCast,← Real.rpow_mul n.le]
  conv_rhs => lhs; rw [← Real.rpow_one N]
  rw [← Real.rpow_add n]
  exact le_of_eq (by congr 1; push_cast; ring)

theorem peaks (params : LocalTestParams) (n : 1 < P.N)
    (q : P.N ^ (-(1/3:ℝ)+params.nu) ≤ F.Q)
    (a : P.N ^ (-(3*params.chi)) ≤ pulseTheta P.N F.p F.Q)
    (g : Guard F params.nu) :
    P.N ^ (3 * params.nu - 6 * params.chi) ≤ F.Dscale ∧
    P.N ^ (2 * params.nu) < F.Dscale ∧ F.ss ≤ P.N ^ (-3 * params.nu/2) := by
  have l := (localAngular_scales P.hN F.p_pos F.hQ q a).2.2
  have low : P.N ^ (3 * params.nu - 6 * params.chi) ≤ F.Dscale := by
    rw [F.Dscale_eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left l F.hQ.le)
    have h := mul_le_mul_of_nonneg_left (cube P.hN q)
      (Real.rpow_pos_of_pos P.hN (-(6 * params.chi))).le
    rw [← Real.rpow_add P.hN, show -(6*params.chi)+3*params.nu =
        3*params.nu-6*params.chi by ring] at h
    refine h.trans_eq ?_
    rw [Real.rpow_sub P.hN,Real.rpow_one,Real.rpow_neg P.hN.le,
      show 2*(3*params.chi) = 6*params.chi by ring]
    ring
  have j : P.N ^ (2 * params.nu) < F.Dscale := lt_of_lt_of_le
    (Real.rpow_lt_rpow_of_exponent_lt n (by
      unfold LocalTestParams.chi; linarith [params.hnu_pos])) low
  exact ⟨low,j,g j⟩

def excess (F : Profile P i j) (A₀ : ℝ) :=
  (A₀ * Real.log P.N)⁻¹ * (F.firstError + F.remote)

theorem excess_bound (n : 3 ≤ P.N) (ap : 0 < A₀) :
    excess F A₀ ≤
      ((F.Cq ^ 2 + F.qFactor * (2 + Real.log F.Cq)^2 * F.K₃)/A₀) *
        Real.log P.N * F.ss / F.Q := by
  have qp := F.hQ
  have hp := F.qFactor_pos
  have jp := F.pos₃
  have sn := F.hss
  have lp := log_pos_of_three_le n
  have h := one_le_pow₀ (one_lt_log_of_three_le n).le (n:=2)
  have l := F.logFactor_upper n
  have i : F.Cq^2 * F.ss / F.Q ≤ F.Cq^2 * F.ss / F.Q * Real.log P.N ^ 2 :=
    le_mul_of_one_le_right (by positivity) h
  unfold excess firstError remote
  have b := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right l qp.le) hp.le)
    (mul_nonneg jp.le sn)
  refine (mul_le_mul_of_nonneg_left (add_le_add i b)
    (by positivity : 0 ≤ (A₀ * Real.log P.N)⁻¹)).trans_eq ?_
  field_simp

end Angles
end Passages
end
end CoulombR12
