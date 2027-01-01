import CoulombR12.Passages.Occupied

/-! Quantified large-N form of the shell and heavy estimates,
using the same asymptotic budgets as Section2.LocalBulk. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages

namespace Individual

private theorem local_exp_probeH {d : ℝ} (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, Real.exp (1 / probeH N) ≤ (N : ℝ) ^ d := by
  have hlog : Tendsto (fun N : ℕ => probeLog N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (max 2 (d⁻¹ ^ 5)),
    eventually_ge_atTop (3 : ℕ)] with N hL hN3
  have hN : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLp : 0 < probeLog N := by have := (le_max_left _ _).trans hL; linarith
  have hh : d⁻¹ ≤ (probeLog N) ^ (1 / 5 : ℝ) := by
    have hL' : d⁻¹ ^ 5 ≤ probeLog N := (le_max_right _ _).trans hL
    have h := Real.rpow_le_rpow (show 0 ≤ d⁻¹ ^ 5 by positivity) hL'
      (by norm_num : (0 : ℝ) ≤ 1/5)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hd.le),
      show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hmul := mul_le_mul_of_nonneg_left hh
    (mul_nonneg hd.le (Real.rpow_nonneg hLp.le (4 / 5 : ℝ)))
  have h1 : (probeLog N) ^ (4 / 5 : ℝ) * (probeLog N) ^ (1 / 5 : ℝ) = probeLog N := by
    rw [← Real.rpow_add hLp]
    norm_num
  have h2 : 1 / probeH N = (probeLog N) ^ (4 / 5 : ℝ) := by
    unfold probeH
    rw [Real.rpow_neg hLp.le, one_div, inv_inv]
  calc
    _ ≤ Real.exp (d * probeLog N) := Real.exp_le_exp.mpr (by
      rw [h2]
      calc
        _ = (d * (probeLog N) ^ (4 / 5 : ℝ)) * d⁻¹ := by field_simp
        _ ≤ _ := hmul.trans_eq (by rw [mul_assoc, h1]))
    _ = _ := by rw [Real.rpow_def_of_pos hN]; unfold probeLog; ring_nf

set_option maxHeartbeats 1000000 in
theorem probe_remainder {C₁ γ ε δ : ℝ}
    (hC : 0 ≤ C₁) (hγ : γ < δ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      2 * (C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1) ≤
        ε * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ) := by
  let d := (δ - γ) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hlog : Tendsto (fun N : ℕ => probeLog N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev := tendsto_natCast_atTop_atTop.eventually
    (eventually_log_mul_rpow_small (a := d) (K := 2 * C₁) (ε := ε) hd (by positivity) hε)
  filter_upwards [local_exp_probeH hd, hev, hlog.eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (3 : ℕ)] with N hExp hSmall hL hN3
  have hN : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLp : 0 < probeLog N := zero_lt_one.trans_le hL
  have hh₀ : 0 < probeH N := Real.rpow_pos_of_pos hLp _
  have hh₁ : probeH N ≤ 1 := by
    unfold probeH
    rw [Real.rpow_neg hLp.le, inv_le_one₀ (Real.rpow_pos_of_pos hLp _)]
    exact Real.one_le_rpow hL (by norm_num)
  have hh : Real.sqrt (probeH N) ≤ 1 := Real.sqrt_le_one.2 hh₁
  have heq : (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * (N : ℝ) ^ d =
      (N : ℝ) ^ (-d) * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ) := by
    rw [← Real.rpow_add hN, ← Real.rpow_add hN]
    congr 1
    dsimp [d]
    ring
  unfold bulkRho
  calc
    _ ≤ 2 * (C₁ * probeLog N * 1 *
        ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * (N : ℝ) ^ d)) := by
      gcongr
    _ = (2 * C₁ * Real.log (N : ℝ) * (N : ℝ) ^ (-d)) * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ) := by
      rw [heq]; unfold probeLog; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg hN.le _)

private theorem local_remainder_eventually {C₁ γ ε : ℝ}
    (hC : 0 ≤ C₁) (hγ : γ < 1 / 6) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      2 * (C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1) ≤
        ε * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
  simpa only [show -(1/2:ℝ)+1/6 = -(1/3:ℝ) by norm_num] using probe_remainder hC hγ hε

theorem local_shellCount_eventually {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℝ in atTop, ((⌈Real.logb 2 N⌉₊ + 1 : ℕ) : ℝ) < N ^ a := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_log_lt_power ha (show 0 < (Real.log 2)⁻¹ + 2 by positivity),
    eventually_ge_atTop (3 : ℝ)] with N hbig hN
  have hL := one_lt_log_of_three_le hN
  have hL2 : 0 ≤ Real.logb 2 N := by rw [Real.logb]; positivity
  have hc := Nat.ceil_lt_add_one hL2
  calc
    _ ≤ Real.logb 2 N + 2 := by push_cast; linarith
    _ ≤ ((Real.log 2)⁻¹ + 2) * Real.log N := by
      rw [Real.logb]; linarith only [hL, show Real.log N / Real.log 2 =
        (Real.log 2)⁻¹ * Real.log N by ring]
    _ < _ := hbig

set_option maxHeartbeats 2000000 in
/-- The physical classification for large N under the conclusions of
the bulk proposition, with the exterior primitive hypothesis removed. -/
theorem firstThree_of_bulk (B : VlasovBackground)
    {β γ A₀ Tbar C₁ ε : ℝ} (params : LocalTestParams)
    (hγ : γ < 1/6) (hA : 0 < A₀) (hTbar : 0 < Tbar) (hC₁ : 0 ≤ C₁) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {Ω : Type*} [MeasurableSpace Ω]
    {S : CharacteristicSample B N Ω} {outcome : Ω} {s : ℝ} {P : GroupSystem N},
    IsPhysicalSystem B S outcome s P →
    (let G := bulkStrongGraph P B.T A₀ β
     (∀ i, (bulkStrongComponent G i).card ≤ bulkK0 β) ∧
     (∀ U, IsUnionOfOneOrTwoStrongComponents G U →
       FormsBulkTestGroupOn B P s (bulkKStar β) U) ∧
     (∀ i A, IsBulkAdmissible G (bulkK0 β) i A → ∀ t ∈ Icc 0 s,
       ‖bulkRemainderIntegral B P i A t‖ ≤
         C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t)) →
    NoStrictFirstThree P params B.T Tbar A₀ →
    (∀ e f : LocalEdge P, e.Adj f →
      (e.omega B.T Tbar A₀).real univ * (f.omega B.T Tbar A₀).real univ ≤
        P.N ^ (1 + params.deltaStar)) →
    (∀ e : LocalEdge P, P.N ^ (2 * params.lam) ≤ (e.omega B.T Tbar A₀).real univ →
      AtScale B e ε) ∧
    (∀ e : LocalEdge P, AtScale B e ε ∨ (e.dStar Tbar).real univ ≤ P.N ^ (-params.a / 2) ∨
      ((e.omega B.T Tbar A₀).real univ ≤ P.N ^ (4 * params.sigma) ∧
        e.outsideMass B.T Tbar A₀ ≤ P.N ^ (-(1 / 1000 : ℝ)))) := by
  let K := 2 * (bulkK0 β : ℝ) * bulkTraceConst B β
  have hK : 0 ≤ K := by dsimp [K]; positivity [bulkTraceConst_pos B β]
  have hweak := local_remainder_eventually hC₁ hγ (show 0 < ε / 4 by positivity)
  have htrace := tendsto_natCast_atTop_atTop.eventually
    (eventually_log_mul_rpow_small (a := params.rho) (K := K ^ 2 * A₀)
      (ε := (ε / 4) ^ 2) params.rho_pos (by positivity) (by positivity))
  have hcountW := tendsto_natCast_atTop_atTop.eventually (local_shellCount_eventually params.hlam_pos)
  have hcountD := tendsto_natCast_atTop_atTop.eventually
    (local_shellCount_eventually (half_pos params.a_pos))
  have hevent := (eventually_ge_atTop (3 : ℕ)).and (hweak.and (htrace.and (hcountW.and hcountD)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hevent
  refine ⟨N₀, ?_⟩
  intro N hlarge Ω _ S outcome s P hP hbulk htest htree
  obtain ⟨hN3, hweak, htrace, hcountW, hcountD⟩ := hN₀ N hlarge
  obtain ⟨hcomp, hgroups, hrem⟩ := hbulk
  let G := bulkStrongGraph P B.T A₀ β
  let R := C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1
  have hPN := hP.2.2.2.2.1
  have hN3P : 3 ≤ P.N := by rw [hPN]; exact_mod_cast hN3
  have hL := log_pos_of_three_le hN3P
  have hh : 0 < probeH N := probeH_pos (by omega)
  have hrem' (i : Fin N) (A : Finset (Fin N)) (hA' : IsBulkAdmissible G (bulkK0 β) i A)
      (t : ℝ) (ht : t ∈ Icc 0 s) : ‖bulkRemainderIntegral B P i A t‖ ≤ R := by
    have ht1 := ht.2.trans (hP.2.1.trans B.hT_le_one)
    refine (hrem i A hA' t ht).trans ?_
    dsimp only [R, bulkRho]
    have hL' : 0 ≤ probeLog N := (probeLog_pos (by omega : 1 < N)).le
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht1 hh.le))
        (Real.rpow_nonneg (by positivity) _)) (by positivity)
  have htr : K * Real.sqrt (A₀ * Real.log P.N * P.N ^ (-params.rho)) ≤ ε / 4 := by
    have hnn : 0 ≤ A₀ * Real.log P.N * P.N ^ (-params.rho) := by positivity [P.hN]
    have hsq : (K * Real.sqrt (A₀ * Real.log P.N * P.N ^ (-params.rho))) ^ 2 ≤ (ε / 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnn, ← mul_assoc, ← mul_assoc, hPN]
      exact htrace
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
  apply classification htest hP.2.2.1 B.hT hN3P hε.le
    (by rw [hPN]; exact hcountW) (by rw [hPN]; exact hcountD.le) htree
  intro e n hne hw
  exact occupied hP params hN3 hA hTbar hε.le hcomp hgroups hrem'
    (by rw [hPN]; exact hweak) htr e n hne hw


theorem heavy (B : VlasovBackground)
    {β γ A₀ Tbar C₁ : ℝ} (params : LocalTestParams)
    (hγ : γ < 1/6) (hA : 0 < A₀) (hTbar : 0 < Tbar) (hC₁ : 0 ≤ C₁) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {Ω : Type*} [MeasurableSpace Ω]
    {S : CharacteristicSample B N Ω} {outcome : Ω} {s : ℝ} {P : GroupSystem N},
    IsPhysicalSystem B S outcome s P →
    (let G := bulkStrongGraph P B.T A₀ β
     (∀ i, (bulkStrongComponent G i).card ≤ bulkK0 β) ∧
     (∀ U, IsUnionOfOneOrTwoStrongComponents G U →
       FormsBulkTestGroupOn B P s (bulkKStar β) U) ∧
     (∀ i A, IsBulkAdmissible G (bulkK0 β) i A → ∀ t ∈ Icc 0 s,
       ‖bulkRemainderIntegral B P i A t‖ ≤
         C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t)) →
    (∀ e f : LocalEdge P, e.Adj f →
      (e.omega B.T Tbar A₀).real univ * (f.omega B.T Tbar A₀).real univ ≤
        P.N ^ (1 + params.deltaStar)) →
    ∀ e : LocalEdge P, P.N ^ (7 / 10 : ℝ) < (e.omega B.T Tbar A₀).real univ →
      signal B e P.t₁ ≤ P.N ^ (-(3 / 10 : ℝ)) := by
  let K := 2 * (bulkK0 β : ℝ) * bulkTraceConst B β
  have hK : 0 ≤ K := by dsimp [K]; positivity [bulkTraceConst_pos B β]
  have hdelta : params.deltaStar < 1/10 :=
    params.deltaStar_le_sigma.trans_lt (params.sigma_le_ten_neg10.trans_lt (by norm_num))
  have hweak := local_remainder_eventually hC₁ hγ (show 0 < (1/2 : ℝ) by norm_num)
  have htrace := tendsto_natCast_atTop_atTop.eventually
    (eventually_log_mul_rpow_small (a := 1 / 10 - params.deltaStar) (K := K ^ 2 * A₀)
      (ε := 1 / 4) (sub_pos.mpr hdelta) (by positivity) (by norm_num))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (3 : ℕ)).and (hweak.and htrace))
  refine ⟨N₀, ?_⟩
  intro N hlarge Ω _ S outcome s P hP hbulk htree e he
  obtain ⟨hN3, hweak, htrace⟩ := hN₀ N hlarge
  obtain ⟨hcomp, hgroups, hrem⟩ := hbulk
  let G := bulkStrongGraph P B.T A₀ β
  let R := C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1
  have hPN := hP.2.2.2.2.1
  have hN3P : 3 ≤ P.N := by rw [hPN]; exact_mod_cast hN3
  have hN := P.hN
  have hN1 : 1 < P.N := by linarith
  have hL := log_pos_of_three_le hN3P
  have hh : 0 < probeH N := probeH_pos (by omega)
  have hL' : 0 ≤ probeLog N := (probeLog_pos (by omega : 1 < N)).le
  have hrem' (i : Fin N) (A : Finset (Fin N)) (hA' : IsBulkAdmissible G (bulkK0 β) i A)
      (t : ℝ) (ht : t ∈ Icc 0 s) : ‖bulkRemainderIntegral B P i A t‖ ≤ R := by
    have ht1 := ht.2.trans (hP.2.1.trans B.hT_le_one)
    refine (hrem i A hA' t ht).trans ?_
    dsimp only [R, bulkRho]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht1 hh.le))
        (Real.rpow_nonneg (by positivity) _)) (by positivity)
  have hnb f (hf : e.Adj f) : (f.omega B.T Tbar A₀).real univ ≤
      P.N ^ (3 / 10 + params.deltaStar) :=
    local_neighbor_of_heavy hN1 he measureReal_nonneg (htree e f hf)
  have hcor := both hP hN3 hA hTbar hcomp hgroups hrem' e hnb
  have hR : 2 * R ≤ (1/2 : ℝ) * P.N ^ (-(3 / 10 : ℝ)) := by
    rw [hPN]
    exact hweak.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by rw [← hPN]; exact hN1.le) (by norm_num)) (by norm_num))
  have heq : P.N ^ (3 / 10 + params.deltaStar) / P.N =
      P.N ^ (-(1 / 10 - params.deltaStar)) * P.N ^ (-(3 / 5 : ℝ)) := by
    calc
      _ = P.N ^ ((3 / 10 + params.deltaStar) - 1) := by
        conv_lhs => arg 2; rw [← Real.rpow_one P.N]
        rw [Real.rpow_sub hN]
      _ = _ := by rw [← Real.rpow_add hN]; congr 1; ring
  have htr : K * Real.sqrt (A₀ * Real.log P.N *
      P.N ^ (3 / 10 + params.deltaStar) / P.N) ≤ (1/2 : ℝ) * P.N ^ (-(3 / 10 : ℝ)) := by
    have harg : 0 ≤ A₀ * Real.log P.N * P.N ^ (3 / 10 + params.deltaStar) / P.N :=
      by positivity
    have hsq : (K * Real.sqrt (A₀ * Real.log P.N *
        P.N ^ (3 / 10 + params.deltaStar) / P.N)) ^ 2 ≤
        ((1/2 : ℝ) * P.N ^ (-(3 / 10 : ℝ))) ^ 2 := by
      rw [show (K * Real.sqrt (A₀ * Real.log P.N *
          P.N ^ (3 / 10 + params.deltaStar) / P.N)) ^ 2 =
          K ^ 2 * (Real.sqrt (A₀ * Real.log P.N *
          P.N ^ (3 / 10 + params.deltaStar) / P.N)) ^ 2 by ring,
        Real.sq_sqrt harg, mul_div_assoc, heq]
      have ht' : K ^ 2 * A₀ * Real.log P.N * P.N ^ (-(1 / 10 - params.deltaStar)) ≤ 1/4 := by
        rw [hPN]
        exact htrace
      have hp : (P.N ^ (-(3 / 10 : ℝ))) ^ (2 : ℕ) = P.N ^ (-(3 / 5 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
        norm_num
      calc
        _ = (K ^ 2 * A₀ * Real.log P.N * P.N ^ (-(1 / 10 - params.deltaStar))) *
            P.N ^ (-(3 / 5 : ℝ)) := by ring
        _ ≤ (1 / 4 : ℝ) * P.N ^ (-(3 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right ht' (Real.rpow_nonneg hN.le _)
        _ = _ := by rw [← hp]; ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
  change _ ≤ 2 * R + K * _ at hcor
  linarith only [hcor, hR, htr]

end Individual
end Passages
end
end CoulombR12
