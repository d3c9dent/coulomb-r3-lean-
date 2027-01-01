import CoulombR12.AngleDetails.Weight

/-! The Hν/10 outside mass is little-o of the trigger level uniformly over every admissible physical prefix. -/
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

/-- Uniform little-o estimate. All fixed constants precede the threshold on N.
The edge, physical prefix, and profile are selected afterwards. -/
theorem uniform (p : LocalTestParams) {Cq : ℝ}
    (tp : 0 < T) (tbp : 0 < Tbar) (ap : 0 < A)
    (cp : 0 < c) (Cp : 0 < C) (hCq : 1 ≤ Cq) (up : 0 < U) (vp : 0 < V)
    (R θ : ℝ) (ep : 0 < ε) :
    ∀ᶠ n : ℝ in atTop, ∀ {k : ℕ} {P : GroupSystem k} {i j : Fin k} (F : Profile P i j),
      P.N = n → P.t₁ ≤ T → F.c = c → F.C = C → F.Cq = Cq → F.K₂ = U → F.K₃ = V →
      F.p ≤ R → pulseTheta P.N F.p F.Q ≤ θ →
      P.N ^ (-(1/3:ℝ)+p.nu) ≤ F.Q →
      P.N ^ (-(3*p.chi)) ≤ pulseTheta P.N F.p F.Q → Guard F p.nu →
      (P.pulseWeightMeasure i j T Tbar A).real {t | P.N^(-p.nu)/10 < |t-F.tau|} <
        ε * (P.N^(1-4*p.chi)*F.Q^2) := by
  let q := Cq*(1+Real.log Cq)^2
  let K := min ((4*C^2*Cq^2)⁻¹) (((8*C^3)*q)⁻¹)
  let B := (Cq/c)^2*(1+C*Cq)^2/K + q*(c^3)⁻¹*((8*C^3)*q)
  let J := (2/T)*U/K
  let W := ((Cq/c)^2+(2/T)*U*R + q*V*(2+Real.log Cq)^2)/A*θ^2
  let D := (Cq^2 + q*(2+Real.log Cq)^2*V)/A
  have hqp := zero_lt_one.trans_le hCq
  have qp : 0 < q := by unfold q; positivity [Real.log_nonneg hCq]
  have kp : 0 < K := by unfold K; exact lt_min (by positivity) (by positivity)
  have bp : 0 ≤ B := by unfold B; positivity
  have jp : 0 ≤ J := by unfold J; positivity
  have dp : 0 ≤ D := by unfold D; positivity
  have small := (tends p (100*B*W) (J*W) D).eventually (gt_mem_nhds ep)
  have wide := eventually_log_mul_rpow_small (K:=10) (ε:=1)
    (show 0 < 2*p.nu - 3*p.chi by unfold LocalTestParams.chi; linarith [p.hnu_pos])
    (by norm_num) zero_lt_one
  filter_upwards [eventually_ge_atTop (3:ℝ),small,wide] with n hn hsmall hwide
    k P i j F eq st lc lC lq lu lv pr hθ speed theta guard
  subst n
  have np := P.hN
  have lp := one_lt_log_of_three_le hn
  have logp := zero_lt_one.trans lp
  have f : F.qFactor = q := by unfold Profile.qFactor q; rw [lq]
  have g := peaks (F:=F) p (by linarith) speed theta guard
  have a := localAngular_scales np F.p_pos F.hQ speed theta
  have hwidth := width p np F.h_pos
    ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 10) lp.le)
      (Real.rpow_nonneg np.le _)).trans hwide) a.1
  have h := F.weightMeasure_tail tp tbp ap hn st hwidth.1
  rw [div_mul_cancel₀ _ F.h_pos.ne', lc,lC,lq,f,lu] at h
  have e := excess_bound (F:=F) hn ap
  rw [lq,f,lv] at e
  have w := weight F tp ap hn st pr hθ
  rw [lc,lq,f,lu,lv] at w
  have r := a.2.1
  rw [show -(2/3:ℝ)-p.nu+3*p.chi = -(2/3+p.nu-3*p.chi) by ring] at r
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right hsmall
    (show 0 < P.N^(1-4*p.chi)*F.Q^2 by positivity [F.hQ]))
  exact combined p np F.hQ logp.le (nonnegative F tp ap hn st) dp jp bp w
    (cube np speed) g.2.2 e h hwidth.2 r

end
end CoulombR12.AngleDetails
