import CoulombR12.Angles.Peaks

/-! Uniform extra error from secondary peaks. It consumes at most
one quarter of the threshold of the interval test. -/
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
  {T Tbar A₀ C c Cq L Θ R ℓ N Q ν χ U V : ℝ}


theorem small (params : LocalTestParams) (a : 0 < A₀) (q : 1 ≤ Cq) (j : 0 < V) :
    ∀ᶠ n : ℝ in atTop, ∀ {k : ℕ} {P : GroupSystem k} {i j : Fin k}
      (F : Profile P i j), P.N = n → F.Cq = Cq → F.K₃ = V →
      P.N ^ (-(1/3:ℝ)+params.nu) ≤ F.Q →
      P.N ^ (-(3*params.chi)) ≤ pulseTheta P.N F.p F.Q → Guard F params.nu →
      excess F A₀ ≤ 1/4 * (P.N ^ (1-4*params.chi)*F.Q^2) := by
  let qf := Cq * (1 + Real.log Cq)^2
  let D := (Cq^2 + qf * (2+Real.log Cq)^2 * V)/A₀
  let d := 9*params.nu/2 - 4*params.chi
  have dn : 0 ≤ D := by
    unfold D qf
    positivity [zero_lt_one.trans_le q]
  have dp : 0 < d := by
    unfold d LocalTestParams.chi
    linarith [params.hnu_pos]
  filter_upwards [eventually_ge_atTop (3:ℝ),
    eventually_log_mul_rpow_small dp dn (show (0:ℝ) < 1/4 by norm_num)]
    with n hn h k P i j F en eq ev fast mid g
  subst n
  have pn := P.hN
  have qp := F.hQ
  have logp := log_pos_of_three_le hn
  have l := (peaks params (by linarith) fast mid g).2.2
  have u := excess_bound (F:=F) hn a
  have e : F.qFactor = qf := by unfold Profile.qFactor qf; rw [eq]
  rw [e,eq,ev] at u
  refine u.trans ?_
  rw [div_le_iff₀ qp]
  have r := mul_le_mul_of_nonneg_left l (mul_nonneg dn logp.le)
  refine r.trans ?_
  have h₁ := mul_le_mul_of_nonneg_right h
    (mul_nonneg (Real.rpow_pos_of_pos pn (-4*params.chi)).le
      (Real.rpow_pos_of_pos pn (3*params.nu)).le)
  rw [mul_assoc (D * Real.log P.N),← Real.rpow_add pn,← Real.rpow_add pn,
    show -d + (-4*params.chi+3*params.nu) = -3*params.nu/2 by unfold d; ring] at h₁
  refine h₁.trans ?_
  rw [Real.rpow_add pn]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cube pn fast) (Real.rpow_pos_of_pos pn (-4*params.chi)).le)
    (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
  rw [sub_eq_add_neg,Real.rpow_add pn,Real.rpow_one,show -(4*params.chi) = -4*params.chi by ring]
  ring

end Angles
end Passages
end
end CoulombR12
