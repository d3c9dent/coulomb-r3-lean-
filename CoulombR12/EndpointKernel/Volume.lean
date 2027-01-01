import CoulombR3.Section2.FanPresent

/-! Summing the dyadic occupation bound with an arbitrary positive speed floor. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.EndpointKernel
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {k m : ℕ} {q C b l : ℝ}

/-- Refinement of Section2.testGroup_close_volume. The summation stops
at the actual common lower speed q instead of the global N^(-1/3) floor. -/
theorem close_volume (k_star : ℕ) (L₀ G C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), k ≤ k_star →
      ∀ (TG : TestGroup k),
        TG.L₀ = L₀ → TG.G = G → TG.C₀ = C₀ → TG.Emax = Emax →
        ∀ i j, TG.sim i j → ∀ q : ℝ, 0 < q → q ≤ 1 →
          (∀ t ∈ TG.J, q ≤ TG.qScale i j t) →
          ∀ p : ℝ, 0 < p →
            volume {t | t ∈ TG.J ∧ TG.r i j t ≤ p} ≤
              ENNReal.ofReal (C * p * q⁻¹) := by
  classical
  obtain ⟨Cshell, hCshell, hshell⟩ :=
    TestGroup.shell_volume_bound k_star L₀ G C₀ Emax hL₀ hG hC₀ hEmax
  refine ⟨4 * Cshell, by linarith, ?_⟩
  intro k hk TG hL₀_eq hG_eq hC₀_eq hE_eq i j hsim q qp qu ql p hp
  let nMax : ℕ := Nat.ceil (Real.logb 2 (q⁻¹))
  let Qn : ℕ → ℝ := fun n => ((2 : ℝ) ^ n)⁻¹
  let idx : Finset ℕ := Finset.range (nMax + 1)
  let piece : ℕ → Set ℝ := fun n =>
    {t | t ∈ TG.J ∧ Qn n / 2 < TG.qScale i j t ∧ TG.qScale i j t ≤ Qn n ∧ TG.r i j t ≤ p}
  let close : Set ℝ := {t | t ∈ TG.J ∧ TG.r i j t ≤ p}
  have hpiece_le : ∀ n ∈ idx, volume (piece n) ≤ ENNReal.ofReal (Cshell * p * (2 : ℝ) ^ n) := by
    intro n hn
    have hQpos : 0 < Qn n := by positivity
    have hQ1 : Qn n ≤ 1 := by
      unfold Qn
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hvol := hshell k hk TG hL₀_eq hG_eq hC₀_eq hE_eq i j hsim (Qn n) hQpos hQ1 p hp
    have hrew : Cshell * p / Qn n = Cshell * p * (2 : ℝ) ^ n := by
      unfold Qn
      field_simp
    simpa [piece, hrew] using hvol
  have hcover : close ⊆ ⋃ n ∈ idx, piece n := by
    intro t ht
    have htJ : t ∈ TG.J := ht.1
    have hq0 : 0 < TG.qScale i j t := TG.qScale_pos hsim htJ
    have hq1 : TG.qScale i j t ≤ 1 := TG.qScale_le_one i j t
    obtain ⟨n, hn_gt, hn_le, hn_log⟩ := exists_dyadic_shell hq0 hq1
    have hinv_le : (TG.qScale i j t)⁻¹ ≤ q⁻¹ := inv_anti₀ qp (ql t htJ)
    have hlog_le : Real.logb 2 (TG.qScale i j t)⁻¹ ≤ Real.logb 2 (q⁻¹) := by
      rw [Real.logb, Real.logb]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (inv_pos.mpr hq0) hinv_le)
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    have hn_max : n ≤ nMax := by
      have hn : (n : ℝ) ≤ (nMax : ℝ) :=
        (hn_log.trans hlog_le).trans (Nat.le_ceil _)
      exact_mod_cast hn
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    refine Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn_max), ?_⟩
    refine ⟨htJ, ?_, hn_le, ht.2⟩
    have hhalf : Qn n / 2 = ((2 : ℝ) ^ (n + 1))⁻¹ := by
      unfold Qn
      rw [pow_succ, mul_inv]
      ring
    rwa [hhalf]
  have hunion : volume close ≤ ∑ n ∈ idx, volume (piece n) :=
    (measure_mono hcover).trans (measure_biUnion_finset_le idx piece)
  have hsum_vol : ∑ n ∈ idx, volume (piece n) ≤
      ∑ n ∈ idx, ENNReal.ofReal (Cshell * p * (2 : ℝ) ^ n) :=
    Finset.sum_le_sum hpiece_le
  have hsum_real : ∑ n ∈ idx, ENNReal.ofReal (Cshell * p * (2 : ℝ) ^ n) =
      ENNReal.ofReal (∑ n ∈ idx, Cshell * p * (2 : ℝ) ^ n) := by
    induction idx using Finset.induction with
    | empty => simp
    | insert n s hn ih =>
        rw [Finset.sum_insert hn, Finset.sum_insert hn, ih, ENNReal.ofReal_add]
        · positivity
        · exact Finset.sum_nonneg fun m _ => by positivity
  have hgeom : ∑ n ∈ idx, (2 : ℝ) ^ n = (2 : ℝ) ^ (nMax + 1) - 1 := by
    unfold idx
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    ring
  have hpow : (2 : ℝ) ^ (nMax + 1) ≤ 4 * q⁻¹ := by
    have hbase : (1:ℝ) ≤ q⁻¹ := (one_le_inv₀ qp).mpr qu
    have hy : (nMax : ℝ) ≤ Real.logb 2 (q⁻¹) + 1 :=
      (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hbase)).le
    have htwo : (2 : ℝ) ^ (nMax + 1) ≤ (2 : ℝ) ^ (Real.logb 2 (q⁻¹) + 2) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      have hcast : ((nMax + 1 : ℕ) : ℝ) = (nMax : ℝ) + 1 := by norm_cast
      linarith
    have hlogb : (2 : ℝ) ^ (Real.logb 2 (q⁻¹)) = q⁻¹ :=
      Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr qp)
    calc (2 : ℝ) ^ (nMax + 1)
        ≤ (2 : ℝ) ^ (Real.logb 2 (q⁻¹) + 2) := htwo
      _ = (2 : ℝ) ^ (Real.logb 2 (q⁻¹)) * (2 : ℝ) ^ 2 := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          ring
      _ = q⁻¹ * 4 := by
          rw [hlogb]
          norm_num
      _ = 4 * q⁻¹ := by ring
  have hsum_le : ∑ n ∈ idx, Cshell * p * (2 : ℝ) ^ n ≤
      4 * Cshell * p * q⁻¹ := by
    have hfac : ∑ n ∈ idx, Cshell * p * (2 : ℝ) ^ n =
        Cshell * p * ∑ n ∈ idx, (2 : ℝ) ^ n := by
      rw [Finset.mul_sum]
    rw [hfac, hgeom]
    have hle : (2 : ℝ) ^ (nMax + 1) - 1 ≤ 4 * q⁻¹ := by linarith
    have hnn : 0 ≤ Cshell * p := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle hnn
    have hre : Cshell * p * (4 * q⁻¹) =
        4 * Cshell * p * q⁻¹ := by ring
    exact hmul.trans_eq hre
  calc volume close
      ≤ ∑ n ∈ idx, ENNReal.ofReal (Cshell * p * (2 : ℝ) ^ n) := hunion.trans hsum_vol
    _ = ENNReal.ofReal (∑ n ∈ idx, Cshell * p * (2 : ℝ) ^ n) := hsum_real
    _ ≤ ENNReal.ofReal (4 * Cshell * p * q⁻¹) :=
        ENNReal.ofReal_le_ofReal hsum_le

end
end CoulombR12.EndpointKernel
