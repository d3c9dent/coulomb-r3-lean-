import CoulombR12.Angles.Margin

/-! Converse at an actual interval test. The two original main errors
and the remote contribution each spend at most a quarter of its mass. -/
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

private theorem eventually_log_squared_small {a K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, K * Real.log N ^ 2 * N ^ (-a) ≤ 1 / 2 := by
  have hhalf : 0 < a / 2 := by linarith
  filter_upwards [eventually_log_mul_rpow_small hhalf hK (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_log_mul_rpow_small (K := 1) hhalf zero_le_one zero_lt_one,
    eventually_ge_atTop (3 : ℝ)] with N h₁ h₂ hN
  have hNp : 0 < N := by linarith
  have hL := log_pos_of_three_le hN
  calc
    _ = (K * Real.log N * N ^ (-(a / 2))) * (1 * Real.log N * N ^ (-(a / 2))) := by
      have he := Real.rpow_add hNp (-(a / 2)) (-(a / 2))
      rw [show -(a / 2) + -(a / 2) = -a by ring] at he
      rw [he]
      ring
    _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul h₁ h₂ (by positivity) (by norm_num)
    _ = _ := by ring

set_option maxHeartbeats 3500000 in
/-- A fast edge carrying the interval test mass has a narrow pulse, and
the given interval must meet the central pulse window. -/
theorem interval {T Tbar A₀ R c C Cq Θ : ℝ}
    (hT : 0 < T) (hTbar : 0 < Tbar) (hA₀ : 0 < A₀) (hR : 0 < R)
    (hc : 0 < c) (hC : 0 < C) (hCq : 1 ≤ Cq) (hΘ : 0 < Θ) (up : 0 < U) (vp : 0 < V) (params : LocalTestParams) :
    ∃ N₀ : ℝ, ∀ {k : ℕ} {P : GroupSystem k} (e : LocalEdge P)
      (F : Profile P e.left e.right),
      N₀ ≤ P.N → 3 ≤ P.N → P.t₁ ≤ T →
      F.c = c → F.C = C → F.Cq = Cq → F.Q = e.initialScale → F.p ≤ R →
      F.K₂ = U → F.K₃ = V → Guard F params.nu →
      pulseTheta P.N F.p F.Q ≤ Θ →
      P.N ^ (-(1 / 3 : ℝ) + params.nu) ≤ e.initialScale →
      ∀ {a b : ℝ}, P.N ^ (1 - 4 * params.chi) * e.initialScale ^ 2 ≤
        (e.omega T Tbar A₀).real (Icc a b) →
      F.h ≤ P.N ^ (-3 * params.nu + 3 * params.chi) ∧
      (Icc a b ∩ {t | |t - F.tau| ≤ P.N ^ (-params.nu) / 10}).Nonempty := by
  let qf := Cq * (1 + Real.log Cq) ^ 2
  let K := min ((4 * C ^ 2 * Cq ^ 2)⁻¹) (((8 * C ^ 3) * qf)⁻¹)
  let Ct := (Cq / c) ^ 2 * (1 + C * Cq) ^ 2 / K + qf * (c ^ 3)⁻¹ * ((8 * C ^ 3) * qf)
  let Ca := (2 / T) * U / K
  let W := ((Cq / c) ^ 2 + (2 / T) * U * R +
    qf * V * (2 + Real.log Cq) ^ 2) / A₀
  have hCq' := zero_lt_one.trans_le hCq
  have hqf : 0 < qf := by dsimp [qf]; positivity [Real.log_nonneg hCq]
  have hK : 0 < K := lt_min (by positivity) (by positivity)
  have hCt : 0 ≤ Ct := by dsimp [Ct]; positivity
  have hCa : 0 ≤ Ca := by dsimp [Ca]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hχ := params.chi_pos
  have hχν : params.chi = params.nu / 1000 := rfl
  have hν := params.hnu_pos
  have hlog := eventually_log_lt_power hχ hW
  have hwid := eventually_log_mul_rpow_small (K := 10) (ε := 1)
    (show 0 < 2 * params.nu - 3 * params.chi by linarith) (by norm_num) zero_lt_one
  have ht₁ := eventually_log_mul_rpow_small (K := 100 * Ct * W * Θ ^ 2) (ε := 1 / 4)
    (show 0 < 4 * params.nu - 10 * params.chi by linarith) (by positivity) (by norm_num)
  have ht₂ := eventually_log_squared_small (K := 2 * Ca * W * Θ ^ 2)
    (show 0 < 2 / 3 + params.nu - 7 * params.chi by linarith) (by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((small params hA₀ hCq vp).and (hlog.and (hwid.and (ht₁.and ht₂))))
  refine ⟨N₀, ?_⟩
  intro k P e F hlarge hN3 hsT hFc hFC hFq hFQ hpR hU hV hg hθu hfast a b hmass
  obtain ⟨err, hlog, hwid, ht₁, ht₂⟩ := hN₀ P.N hlarge
  let n := P.N
  let θ := pulseTheta P.N F.p F.Q
  let w := P.totalWeight e.left e.right T A₀
  have hn : 0 < n := P.hN
  have hn1 : 1 ≤ n := by dsimp [n]; linarith
  have hL := one_lt_log_of_three_le hN3
  have hqf_eq : F.qFactor = qf := by unfold Profile.qFactor qf; rw [hFq]
  have hw_eq : (e.omega T Tbar A₀).real univ = w :=
    P.pulseWeightMeasure_real_univ _ _ F.h0 F.hsim F.hsep hT hTbar hA₀ hN3 hsT
  let : IsFiniteMeasure (e.omega T Tbar A₀) :=
    ⟨lt_top_iff_ne_top.2 (e.omega_finite F.h0 hT hN3)⟩
  have hmass' : n ^ (1 - 4 * params.chi) * F.Q ^ 2 ≤ w := by
    rw [hFQ, ← hw_eq]
    exact hmass.trans (measureReal_mono (subset_univ _))
  have hθp : 0 < θ := by dsimp [θ, pulseTheta]; positivity [F.hQ, F.p_pos, P.hN]
  have hWscale : F.Wscale = n * F.Q ^ 2 * θ ^ 2 := by
    unfold Profile.Wscale pulseAmp θ pulseTheta n
    field_simp [P.hN.ne', F.p_pos.ne', F.hQ.ne']
  have hw : w ≤ W * Real.log n * (n * F.Q ^ 2 * θ ^ 2) := by
    have hw := F.totalWeight_upper hT hA₀ hN3 hsT hpR
    rw [hFc, hFq, hqf_eq, hWscale,hU,hV] at hw
    convert hw using 1
    dsimp [W, n]
    ring
  have hθl : n ^ (-(3 * params.chi)) ≤ θ := by
    by_contra! hlt
    have hlog' : W * Real.log n ≤ n ^ params.chi := hlog.le
    have hnum : n ^ (1 - 4 * params.chi) ≤ W * Real.log n * (n * θ ^ 2) := by
      have hh := hmass'.trans hw
      have hEq : W * Real.log n * (n * F.Q ^ 2 * θ ^ 2) =
          (W * Real.log n * (n * θ ^ 2)) * F.Q ^ 2 := by ring
      rw [hEq] at hh
      exact le_of_mul_le_mul_right hh (sq_pos_of_pos F.hQ)
    have hs := pow_lt_pow_left₀ hlt hθp.le (by norm_num : 2 ≠ 0)
    have hsm : W * Real.log n * (n * θ ^ 2) < n ^ (1 - 4 * params.chi) := by
      refine ((mul_le_mul_of_nonneg_right hlog' (by positivity)).trans_lt
        (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hs hn)
          (Real.rpow_pos_of_pos hn _))).trans_le ?_
      have he : n ^ params.chi * (n * (n ^ (-(3 * params.chi))) ^ 2) =
          n ^ (1 - 5 * params.chi) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
        nth_rw 2 [← Real.rpow_one n]
        rw [← Real.rpow_add hn, ← Real.rpow_add hn]
        congr 1
        norm_num
        ring
      rw [he]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    exact (not_lt_of_ge hnum) hsm
  obtain ⟨hwidth, hpQ, _⟩ := localAngular_scales hn F.p_pos F.hQ (hFQ.symm ▸ hfast) hθl
  let H := n ^ (-params.nu)
  let M := (H / 10) / F.h
  have hH : 0 < H := Real.rpow_pos_of_pos hn _
  have hRatio : F.h / (H / 10) ≤ 10 * n ^ (-(2 * params.nu - 3 * params.chi)) := by
    have hh := div_le_div_of_nonneg_right hwidth (show 0 ≤ H / 10 by positivity)
    refine hh.trans_eq ?_
    dsimp [H]
    rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hn.le]
    rw [mul_comm _ (10 : ℝ), mul_assoc, ← Real.rpow_add hn]
    congr 2
    ring
  have hRatio₁ : F.h / (H / 10) ≤ 1 := hRatio.trans
    ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 10) hL.le)
      (Real.rpow_nonneg hn.le _)).trans hwid)
  have hM : 1 ≤ M := (le_div_iff₀ F.h_pos).2
    (by simpa only [one_mul] using (div_le_iff₀ (show 0 < H / 10 by positivity)).1 hRatio₁)
  have hMroot : M⁻¹ ≤ 10 * n ^ (-(2 * params.nu - 3 * params.chi)) := by
    unfold M
    rwa [inv_div]
  have hMsq : (M ^ 2)⁻¹ ≤ 100 * n ^ (-(4 * params.nu - 6 * params.chi)) := by
    calc
      _ = M⁻¹ ^ 2 := (inv_pow M 2).symm
      _ ≤ _ ^ 2 := pow_le_pow_left₀ (by positivity [zero_lt_one.trans_le hM]) hMroot 2
      _ = _ := by
        rw [mul_pow, show (10 : ℝ) ^ 2 = 100 by norm_num]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
        congr 1
        norm_num
        ring
  have hWθ : w ≤ W * Θ ^ 2 * Real.log n * n * F.Q ^ 2 := by
    refine hw.trans ?_
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθp.le hθu 2)
      (show 0 ≤ W * Real.log n * (n * F.Q ^ 2) by positivity)
    nlinarith only [hh]
  have hmid₁ : Ct * (M ^ 2)⁻¹ * w ≤ (1 / 4 : ℝ) * (n ^ (1 - 4 * params.chi) * F.Q ^ 2) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hMsq hCt) hWθ (measureReal_nonneg.trans_eq hw_eq) (by positivity)).trans ?_
    have hmult := mul_le_mul_of_nonneg_right ht₁ (show 0 ≤ n ^ (1 - 4 * params.chi) * F.Q ^ 2 by positivity)
    have he : n ^ (-(4 * params.nu - 10 * params.chi)) * n ^ (1 - 4 * params.chi) =
        n ^ (-(4 * params.nu - 6 * params.chi)) * n := by
      calc
        _ = n ^ (-(4 * params.nu - 10 * params.chi) + (1 - 4 * params.chi)) :=
          (Real.rpow_add hn _ _).symm
        _ = n ^ (-(4 * params.nu - 6 * params.chi) + 1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hn, Real.rpow_one]
    have hEq : (100 * Ct * W * Θ ^ 2 * Real.log n * n ^ (-(4 * params.nu - 10 * params.chi))) *
        (n ^ (1 - 4 * params.chi) * F.Q ^ 2) =
        Ct * (100 * n ^ (-(4 * params.nu - 6 * params.chi))) *
          (W * Θ ^ 2 * Real.log n * n * F.Q ^ 2) := by
      linear_combination (100 * Ct * W * Θ ^ 2 * Real.log n * F.Q ^ 2) * he
    rwa [hEq] at hmult
  have hmid₂ : Ca * Real.log n * (F.p * F.Q) * w ≤
      (1 / 4 : ℝ) * (n ^ (1 - 4 * params.chi) * F.Q ^ 2) := by
    have hh : Ca * W * Θ ^ 2 * Real.log n ^ 2 * n ^ (-(2 / 3 + params.nu - 7 * params.chi)) ≤ 1 / 4 := by
      dsimp [n] at *
      linarith only [ht₂, show 2 * Ca * W * Θ ^ 2 * Real.log P.N ^ 2 *
        P.N ^ (-(2 / 3 + params.nu - 7 * params.chi)) =
          2 * (Ca * W * Θ ^ 2 * Real.log P.N ^ 2 * P.N ^ (-(2 / 3 + params.nu - 7 * params.chi))) by ring]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hpQ (by positivity)) hWθ
      (measureReal_nonneg.trans_eq hw_eq) (by positivity)).trans ?_
    have hmult := mul_le_mul_of_nonneg_right hh (show 0 ≤ n ^ (1 - 4 * params.chi) * F.Q ^ 2 by positivity)
    rw [show (Ca * W * Θ ^ 2 * Real.log n ^ 2 * n ^ (-(2 / 3 + params.nu - 7 * params.chi))) *
        (n ^ (1 - 4 * params.chi) * F.Q ^ 2) =
      Ca * Real.log n * n ^ (-(2 / 3 : ℝ) - params.nu + 3 * params.chi) *
        (W * Θ ^ 2 * Real.log n * n * F.Q ^ 2) by
          have he : n ^ (-(2 / 3 + params.nu - 7 * params.chi)) * n ^ (1 - 4 * params.chi) =
              n ^ (-(2 / 3 : ℝ) - params.nu + 3 * params.chi) * n := by
            calc
              _ = n ^ (-(2 / 3 + params.nu - 7 * params.chi) + (1 - 4 * params.chi)) :=
                (Real.rpow_add hn _ _).symm
              _ = n ^ (-(2 / 3 : ℝ) - params.nu + 3 * params.chi + 1) := by congr 1; ring
              _ = _ := by rw [Real.rpow_add hn, Real.rpow_one]
          linear_combination (Ca * W * Θ ^ 2 * Real.log n ^ 2 * F.Q ^ 2) * he] at hmult
    exact hmult
  refine ⟨hwidth, ?_⟩
  by_contra! hnone
  let U := {t | H / 10 < |t - F.tau|}
  have hsub : Icc a b ⊆ U := by
    intro t ht
    change H / 10 < |t - F.tau|
    apply lt_of_not_ge
    intro hc
    have hm : t ∈ Icc a b ∩ {t | |t - F.tau| ≤ P.N ^ (-params.nu) / 10} := ⟨ht, hc⟩
    rw [hnone] at hm
    exact hm
  have htail := F.weightMeasure_tail hT hTbar hA₀ hN3 hsT hM
  rw [show M * F.h = H / 10 from div_mul_cancel₀ _ F.h_pos.ne',
    hFc, hFC, hFq, hqf_eq,hU] at htail
  have ht : (e.omega T Tbar A₀).real U ≤
      (Ct * (M ^ 2)⁻¹ + Ca * Real.log n * (F.p * F.Q)) * w + excess F A₀ := htail
  have hm := (measureReal_mono (μ := e.omega T Tbar A₀) hsub).trans ht
  rw [← hFQ] at hmass
  have hpositive : 0 < n ^ (1 - 4 * params.chi) * F.Q ^ 2 :=
    mul_pos (Real.rpow_pos_of_pos hn _) (sq_pos_of_pos F.hQ)
  have x := err F rfl hFq hV (hFQ.symm ▸ hfast) hθl hg
  change excess F A₀ ≤ 1/4 * (n ^ (1-4*params.chi)*F.Q^2) at x
  linarith only [hm, hmass, hmid₁, hmid₂, hpositive,x]
end Angles
end Passages
end
end CoulombR12
