import CoulombR12.Fan.Scales
import CoulombR3.Section2.FanPhysical

/-! Detection of an unmarked edge in the new coarse range. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000

lemma α₀_div : α₀ = γ₀ / 200000 := by
  unfold α₀ β₀
  rw [div_div]
  congr 1
  norm_num

lemma α₀_lt_γ₀ : α₀ < γ₀ := by
  rw [α₀_div]
  have hγ : 0 < γ₀ := γ₀_pos
  linarith

lemma inner_sq_mul (N : ℝ) (hN : 0 < N) :
    N * inner N ^ 2 = N ^ (4 * γ₀) := by
  unfold inner
  calc
    N * (N ^ (-(1 / 2 : ℝ) + 2 * γ₀)) ^ 2
        = N ^ (1 : ℝ) * (N ^ (-(1 / 2 : ℝ) + 2 * γ₀)) ^ (2 : ℝ) := by
          congr 1
          · exact (Real.rpow_one N).symm
          · exact (Real.rpow_natCast _ 2).symm
    _ = N ^ (1 : ℝ) * N ^ ((-(1 / 2 : ℝ) + 2 * γ₀) * 2) := by
          rw [← Real.rpow_mul hN.le]
    _ = N ^ ((1 : ℝ) + (-(1 / 2 : ℝ) + 2 * γ₀) * 2) := by
          rw [← Real.rpow_add hN]
    _ = N ^ (4 * γ₀) := by ring_nf

lemma scale_le_one {N : ℝ} (hN : 1 ≤ N) : scale N ≤ 1 := by
  unfold scale
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hexp : -(1 / 2 : ℝ) + 3 * γ₀ ≤ 0 := by
    have hγ : γ₀ ≤ 1 / 6 := by
      unfold γ₀
      norm_num
    linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos hN hexp
/-- For large `N`, a logarithmic factor is at most `N^{γ₀}`. -/
theorem eventually_log_le_inner_power :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N → Real.log N ≤ N ^ γ₀ := by
  have hε : 0 < γ₀ / 2 := by linarith [γ₀_pos]
  have hconst : 0 ≤ 1 / (γ₀ / 2) := by positivity
  obtain ⟨A, hA, hEv⟩ :=
    eventually_const_mul_rpow_le (μ := 0) (ν := γ₀ / 2) (C := 1 / (γ₀ / 2))
      hε hconst
  refine ⟨max 3 A, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro N hN
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN3
  have hAle : A ≤ N := le_trans (le_max_right _ _) hN
  have hlog : Real.log N ≤ N ^ (γ₀ / 2) / (γ₀ / 2) :=
    Real.log_le_rpow_div hN0.le hε
  have hpow : 1 / (γ₀ / 2) ≤ N ^ (γ₀ / 2) := by
    have h := hEv N hAle
    simpa using h
  have hhalf : N ^ (γ₀ / 2) * N ^ (γ₀ / 2) = N ^ γ₀ := by
    rw [← Real.rpow_add hN0]
    ring_nf
  calc
    Real.log N ≤ N ^ (γ₀ / 2) / (γ₀ / 2) := hlog
    _ = N ^ (γ₀ / 2) * (1 / (γ₀ / 2)) := by ring
    _ ≤ N ^ (γ₀ / 2) * N ^ (γ₀ / 2) :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hN0.le _)
    _ = N ^ γ₀ := hhalf

/-- The second-moment budget divided by `b₀²` is strictly smaller than the presence
threshold `N^{-α₀}`, for every `L ≤ N^{γ₀}` and all large `N`. -/
theorem eventually_fan_present_below (A0 C : ℝ) (hA0 : 0 < A0) (hC : 0 ≤ C) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N → ∀ L : ℝ, 0 ≤ L → L ≤ N ^ γ₀ →
      (2 + C) * L ^ 3 / (A0 * N * inner N ^ 2) < N ^ (-α₀) := by
  have hgap : 0 < γ₀ - α₀ := by linarith [α₀_lt_γ₀]
  have hconst : 0 ≤ (2 + C) / A0 := by positivity
  obtain ⟨A, hA, hEv⟩ :=
    eventually_const_mul_rpow_le (μ := 0) (ν := γ₀ - α₀)
      (C := (2 + C) / A0 + 1) (by linarith) (by linarith)
  refine ⟨max 1 A, le_max_left _ _, ?_⟩
  intro N hN L hL hLγ
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hAle : A ≤ N := le_trans (le_max_right _ _) hN
  have hgrow : (2 + C) / A0 + 1 ≤ N ^ (γ₀ - α₀) := by
    simpa using hEv N hAle
  have hstrict : (2 + C) / A0 < N ^ (γ₀ - α₀) := by linarith
  have hinner : N * inner N ^ 2 = N ^ (4 * γ₀) := inner_sq_mul N hN0
  have hLpow : L ^ 3 ≤ N ^ (3 * γ₀) := by
    have hbase : L ≤ N ^ γ₀ := hLγ
    have hcube : L ^ 3 ≤ (N ^ γ₀) ^ 3 :=
      pow_le_pow_left₀ hL hbase 3
    have hrew : (N ^ γ₀) ^ 3 = N ^ (3 * γ₀) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      congr 1
      ring
    exact hcube.trans_eq hrew
  have hcoeff : 0 ≤ (2 + C) / A0 := hconst
  have hmain : (2 + C) / A0 * L ^ 3 * N ^ (-(4 * γ₀)) ≤
      (2 + C) / A0 * N ^ (-γ₀) := by
    have hnonneg : 0 ≤ N ^ (-(4 * γ₀)) := Real.rpow_nonneg hN0.le _
    calc
      (2 + C) / A0 * L ^ 3 * N ^ (-(4 * γ₀))
          ≤ (2 + C) / A0 * N ^ (3 * γ₀) * N ^ (-(4 * γ₀)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hLpow hcoeff) hnonneg
      _ = (2 + C) / A0 * N ^ (-γ₀) := by
            have hassoc : (2 + C) / A0 * N ^ (3 * γ₀) * N ^ (-(4 * γ₀)) =
                (2 + C) / A0 * (N ^ (3 * γ₀) * N ^ (-(4 * γ₀))) := by ring
            rw [hassoc, ← Real.rpow_add hN0]
            exact congrArg (fun e => (2 + C) / A0 * N ^ e) (by ring)
  have htail : (2 + C) / A0 * N ^ (-γ₀) < N ^ (-α₀) := by
    have hpos : 0 < N ^ (-γ₀) := Real.rpow_pos_of_pos hN0 _
    calc
      (2 + C) / A0 * N ^ (-γ₀)
          < N ^ (γ₀ - α₀) * N ^ (-γ₀) :=
            mul_lt_mul_of_pos_right hstrict hpos
      _ = N ^ (-α₀) := by
            rw [← Real.rpow_add hN0]
            exact congrArg (fun e => N ^ e) (by ring)
  have hrewrite : (2 + C) * L ^ 3 / (A0 * N * inner N ^ 2) =
      (2 + C) / A0 * L ^ 3 * N ^ (-(4 * γ₀)) := by
    have hden : N * inner N ^ 2 ≠ 0 := by
      have : 0 < N * inner N ^ 2 := by
        rw [hinner]
        exact Real.rpow_pos_of_pos hN0 _
      exact ne_of_gt this
    calc
      (2 + C) * L ^ 3 / (A0 * N * inner N ^ 2)
          = (2 + C) * L ^ 3 / (A0 * (N * inner N ^ 2)) := by ring
      _ = (2 + C) / A0 * L ^ 3 * (N * inner N ^ 2)⁻¹ := by
            rw [div_eq_mul_inv]
            ring
      _ = (2 + C) / A0 * L ^ 3 * (N ^ (4 * γ₀))⁻¹ := by rw [hinner]
      _ = (2 + C) / A0 * L ^ 3 * N ^ (-(4 * γ₀)) := by
            rw [← Real.rpow_neg hN0.le]
  exact (hrewrite.trans_le hmain).trans_lt htail

/-- A present edge, `w ≥ N^{-α₀}`, must meet `r q ≤ b₀`. Otherwise the second-moment
budget forces the weight below the presence threshold. -/
theorem fan_present_forces_close (A0 C : ℝ) (hA0 : 0 < A0) (hC : 0 ≤ C) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N L w : ℝ, N0 ≤ N → 0 ≤ L → L ≤ N ^ γ₀ →
      w * inner N ^ 2 ≤ (2 + C) * L ^ 3 / (A0 * N) →
      N ^ (-α₀) ≤ w → False := by
  obtain ⟨N0, hN0, hEv⟩ := eventually_fan_present_below A0 C hA0 hC
  refine ⟨N0, hN0, ?_⟩
  intro N L w hN hL hLγ hmoment hpresent
  have hN1 : 1 ≤ N := le_trans hN0 hN
  have hN0' : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hb0 : 0 < inner N := inner_pos hN0'
  have hw : w ≤ (2 + C) * L ^ 3 / (A0 * N) / inner N ^ 2 :=
    fan_weight_from_moment hb0 hmoment
  have hdiv : (2 + C) * L ^ 3 / (A0 * N) / inner N ^ 2 =
      (2 + C) * L ^ 3 / (A0 * N * inner N ^ 2) := by
    ring
  have hlt := hEv N hN L hL hLγ
  exact not_lt.mpr hpresent (hw.trans_eq hdiv |>.trans_lt hlt)
/-- The scale relations `b₀ ≤ b/4` and `K b₀ ≤ b/4` hold for large `N`. -/
theorem eventually_fan_hit_small (K : ℝ) (_hK : 0 ≤ K) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N →
      inner N ≤ scale N / 4 ∧ K * inner N ≤ scale N / 4 := by
  have hC : 0 ≤ max (4 * K) 4 := by positivity
  obtain ⟨A, hA, hEv⟩ :=
    eventually_const_mul_rpow_le (μ := (0 : ℝ)) (ν := γ₀) (C := max (4 * K) 4)
      γ₀_pos hC
  refine ⟨max 1 A, le_max_left _ _, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hAle : A ≤ N := le_trans (le_max_right _ _) hN
  have hpow : max (4 * K) 4 ≤ N ^ γ₀ := by simpa using hEv N hAle
  have h4 : 4 ≤ N ^ γ₀ := le_trans (le_max_right _ _) hpow
  have hK4 : 4 * K ≤ N ^ γ₀ := le_trans (le_max_left _ _) hpow
  have hscale : 0 < scale N := by
    unfold scale
    exact Real.rpow_pos_of_pos hN0 _
  have hratio : inner N = scale N * N ^ (-γ₀) := by
    unfold inner scale
    rw [← Real.rpow_add hN0]
    exact congrArg (fun e => N ^ e) (by ring)
  have hneg : N ^ (-γ₀) = (N ^ γ₀)⁻¹ := Real.rpow_neg hN0.le γ₀
  have hinner : 4 * inner N ≤ scale N := by
    rw [hratio, hneg]
    have hinv : 4 * (N ^ γ₀)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hN0 _)]
      exact h4
    calc
      4 * (scale N * (N ^ γ₀)⁻¹) = scale N * (4 * (N ^ γ₀)⁻¹) := by ring
      _ ≤ scale N * 1 :=
        mul_le_mul_of_nonneg_left hinv hscale.le
      _ = scale N := mul_one _
  have hKinner : 4 * K * inner N ≤ scale N := by
    rw [hratio, hneg]
    have hinv : 4 * K * (N ^ γ₀)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hN0 _)]
      exact hK4
    calc
      4 * K * (scale N * (N ^ γ₀)⁻¹) = scale N * (4 * K * (N ^ γ₀)⁻¹) := by ring
      _ ≤ scale N * 1 :=
        mul_le_mul_of_nonneg_left hinv hscale.le
      _ = scale N := mul_one _
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    linarith [hinner]
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    linarith [hKinner]
/-- A present edge on a test group meets `r q ≤ b₀` at some time.
`b₀ = inner N = N^{-1/2 + 2 γ₀}`, and presence means the weight is at least `N^{-α₀}`. -/
theorem testGroup_present_edge_hits (k_star : ℕ) (L₀ G C₀ Emax A0 : ℝ)
    (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax) (hA0 : 0 < A0) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ (k : ℕ), k ≤ k_star →
      ∀ (TG : TestGroup k),
        TG.L₀ = L₀ → TG.G = G → TG.C₀ = C₀ → TG.Emax = Emax →
        ∀ i j, TG.sim i j →
          ∀ T : ℝ, 0 < T → TG.t₁ ≤ T →
            N0 ≤ TG.N →
            TG.N ^ (-α₀) ≤ totalWeight TG i j T A0 →
            ∃ t ∈ TG.J, TG.r i j t * TG.qScale i j t ≤ inner TG.N := by
  obtain ⟨C, hCpos, hmom⟩ :=
    TestGroup.totalWeight_rq_second_moment k_star L₀ G C₀ Emax hL₀ hG hC₀ hEmax
  obtain ⟨Nclose, hNclose, hforce⟩ :=
    fan_present_forces_close A0 (C + 1) hA0 (by linarith)
  obtain ⟨Nlog, _, hlog⟩ := eventually_log_le_inner_power
  refine ⟨max (max Nclose Nlog) 3, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro k hk TG hL₀_eq hG_eq hC₀_eq hE_eq i j hsim T hT hsT hN hw
  by_contra hmiss
  have hb0 : 0 < inner TG.N := inner_pos (lt_of_lt_of_le (by norm_num) hN)
  have hle : ∀ t ∈ TG.J, inner TG.N ≤ TG.r i j t * TG.qScale i j t := by
    intro t ht
    have hnot : ¬ TG.r i j t * TG.qScale i j t ≤ inner TG.N := by
      intro hbad
      exact hmiss ⟨t, ht, hbad⟩
    exact (not_le.mp hnot).le
  have hmom' :=
    hmom k hk TG hL₀_eq hG_eq hC₀_eq hE_eq i j hsim T A0 (inner TG.N) hT hA0 hsT hb0 hle
  let L : ℝ := Real.log TG.N
  have hLgt : 1 < L := one_lt_log_of_three_le TG.hN3
  have hL1 : 1 ≤ L := le_of_lt hLgt
  have hceil : (blockCount TG.N : ℝ) ≤ L + 1 := by
    unfold blockCount
    exact (Nat.ceil_lt_add_one
      (Real.log_nonneg (by linarith [TG.hN3] : (1 : ℝ) ≤ TG.N))).le
  have hm : 1 + (blockCount TG.N : ℝ) ≤ 3 * L := by
    have h12 : L + 2 ≤ 3 * L := by linarith
    linarith
  have hbudget :=
    rq_moment_le_present_budget (A0 := A0) (C := C) (L := L)
      (m := (blockCount TG.N : ℝ)) (N := TG.N) hA0 hL1 TG.hN hm
  have hmoment : totalWeight TG i j T A0 * inner TG.N ^ 2 ≤
      (2 + (C + 1)) * L ^ 3 / (A0 * TG.N) := hmom'.trans hbudget
  have hNclose_le : Nclose ≤ TG.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNlog_le : Nlog ≤ TG.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hLγ : L ≤ TG.N ^ γ₀ := hlog TG.N hNlog_le
  exact hforce TG.N L (totalWeight TG i j T A0) hNclose_le
    (le_trans (by norm_num) hL1) hLγ hmoment hw

/-- The weight threshold of a physical edge gives a witness on the physical prefix.
The two labels are put in the same test group by taking the union of their strong
components. Equality of weights uses agreement on the whole prefix. -/
theorem fan_physical_present_hit (B : VlasovBackground) (A₀ : ℝ) (hA₀ : 0 < A₀)
    (kmax : ℕ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
      {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N}
      {G : SimpleGraph (Fin N)},
      N₀ ≤ N → IsPhysicalSystem B S ω s P →
      (∀ U, IsUnionOfOneOrTwoStrongComponents G U → FormsBulkTestGroupOn B P s kmax U) →
      ∀ i j : Fin N, i ≠ j →
        (N : ℝ) ^ (-α₀) ≤ bulkWeight P B.T A₀ i j →
        ∃ t ∈ Icc (0 : ℝ) s, P.r i j t * P.qScale i j t ≤ inner N := by
  obtain ⟨M, _, hhit⟩ := testGroup_present_edge_hits kmax B.L0 1 B.C0 B.Emax A₀
    B.hL0 zero_le_one (by linarith [B.hC0]) B.hEmax hA₀
  refine ⟨max 3 ⌈M⌉₊, le_max_left _ _, ?_⟩
  intro N Ω _ S ω s P G hN hP hgroups i j hij hw
  obtain ⟨hs0, hsT, ht0P, ht1P, hPN, _, hcls, _⟩ := hP
  let U := bulkStrongComponent G i ∪ bulkStrongComponent G j
  obtain ⟨m, e, TG, _, hm, hmem, ht0, ht1, hNtg, hL, hC, hE, hG, hclstg,
    hx, hv, _, _⟩ := hgroups U ⟨i, j, rfl⟩
  obtain ⟨a, rfl⟩ := (hmem i).mp (Finset.mem_union_left _ (self_mem_bulkStrongComponent G i))
  obtain ⟨b, rfl⟩ := (hmem j).mp (Finset.mem_union_right _ (self_mem_bulkStrongComponent G j))
  have hab : a ≠ b := fun hab => hij (congrArg e hab)
  have hsim : TG.sim a b := ⟨by rw [hclstg], hab⟩
  have hsimP : P.sim (e a) (e b) := ⟨by rw [hcls], hij⟩
  have hxP (k : Fin m) (t : ℝ) (ht : t ∈ Icc 0 P.t₁) :
      P.x (e k) t = TG.x k t := (hx k t (by simpa only [ht1P] using ht)).symm
  have hvP (k : Fin m) (t : ℝ) (ht : t ∈ Icc 0 P.t₁) :
      P.v (e k) t = TG.v k t := (hv k t (by simpa only [ht1P] using ht)).symm
  have hsep : ∀ t ∈ Icc 0 TG.t₁, 0 < TG.toGroupSystem.r a b t := by
    intro t ht
    exact TG.hsep a b hsim.1 hsim.2 t (by simpa only [GroupSystem.J, ht0] using ht)
  have h3 : 3 ≤ P.N := by rw [hPN]; exact_mod_cast le_trans (le_max_left _ _) hN
  have hle := GroupSystem.totalWeight_le_of_agree P TG.toGroupSystem (e a) (e b) a b
    hNtg.symm (hxP a) (hxP b) (hvP a) (hvP b) ht0P ht0 (by rw [ht1P, ht1])
    h3 B.T A₀ B.hT hA₀ hsimP hsim hsep
  have hlarge : M ≤ TG.N := by
    rw [hNtg, hPN]
    exact (Nat.le_ceil M).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hW : TG.N ^ (-α₀) ≤ TG.totalWeight a b B.T A₀ := by
    rw [hNtg, hPN]
    exact hw.trans hle
  obtain ⟨t, ht, hrt⟩ := hhit m hm TG hL hG hC hE a b hsim B.T (by linarith [B.hT])
    (ht1 ▸ hsT) hlarge hW
  have ht' : t ∈ Icc 0 s := by simpa only [GroupSystem.J, ht0, ht1] using ht
  have hr : TG.r a b t = P.r (e a) (e b) t := by
    change ‖TG.x a t - TG.x b t‖ = _
    rw [hx a t ht', hx b t ht']
    rfl
  have hq : TG.qScale a b t = P.qScale (e a) (e b) t := by
    unfold TestGroup.qScale GroupSystem.qScale TestGroup.vRel GroupSystem.vRel
    rw [hr, hv a t ht', hv b t ht', hNtg]
  exact ⟨t, ht', by rwa [hr, hq, hNtg, hPN] at hrt⟩

/-- A physical edge witness transfers to the position and velocity of the substituted
paths, including when the physical scale is clipped at one. -/
theorem fan_physical_hit_transfer {N K : ℝ} (hN : 1 ≤ N) (hK : 0 ≤ K)
    (hb₀ : inner N ≤ scale N / 4)
    (herr : 2 * K * inner N ≤ scale N / 4)
    {x y u v X Y U V : R3}
    (hx : ‖X - x‖ ≤ K * inner N) (hy : ‖Y - y‖ ≤ K * inner N)
    (hu : ‖U - u‖ ≤ K * inner N) (hv : ‖V - v‖ ≤ K * inner N)
    (hphysical :
      ‖x - y‖ * min 1 (‖x - y‖ + ‖u - v‖ + (Real.sqrt (N * ‖x - y‖))⁻¹) ≤ inner N) :
    ‖X - Y‖ ≤ 4 * scale N / min 1 (max (Real.sqrt (scale N)) ‖U - V‖) := by
  let b := scale N
  let b₀ := inner N
  let q := min 1 (‖x - y‖ + ‖u - v‖ + (Real.sqrt (N * ‖x - y‖))⁻¹)
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hb1 : b ≤ 1 := scale_le_one hN
  have hb₀0 : 0 ≤ b₀ := (inner_pos (by linarith)).le
  have hs : ‖X - Y‖ ≤ ‖x - y‖ + (2 * K) * b₀ := by
    have hnorm := norm_sub_le (X - Y - (x - y)) (-(x - y))
    have hrewrite : X - Y - (x - y) = (X - x) - (Y - y) := by abel
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at hnorm
    rw [hrewrite] at hnorm
    linarith [norm_sub_le (X - x) (Y - y)]
  have hvel : ‖U - V‖ ≤ ‖u - v‖ + (2 * K) * b₀ := by
    have hnorm := norm_sub_le (U - V - (u - v)) (-(u - v))
    have hrewrite : U - V - (u - v) = (U - u) - (V - v) := by abel
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at hnorm
    rw [hrewrite] at hnorm
    linarith [norm_sub_le (U - u) (V - v)]
  by_cases hq : q = 1
  · change ‖x - y‖ * q ≤ b₀ at hphysical
    rw [hq, mul_one] at hphysical
    have hB : 0 < min 1 (max (Real.sqrt b) ‖U - V‖) :=
      lt_min zero_lt_one ((Real.sqrt_pos.mpr hb).trans_le (le_max_left _ _))
    apply (le_div_iff₀ hB).mpr
    grw [min_le_left (1 : ℝ)]
    simp only [mul_one]
    linarith
  · have heq : q = ‖x - y‖ + ‖u - v‖ + (Real.sqrt (N * ‖x - y‖))⁻¹ := by
      dsimp [q] at hq ⊢
      rw [min_eq_right (le_of_not_ge fun h => hq (min_eq_left h))]
    by_cases hsep : x = y
    · have hB : 0 < min 1 (max (Real.sqrt b) ‖U - V‖) :=
        lt_min zero_lt_one ((Real.sqrt_pos.mpr hb).trans_le (le_max_left _ _))
      apply (le_div_iff₀ hB).mpr
      grw [min_le_left (1 : ℝ)]
      simp [hsep] at hs
      linarith
    · have hpos : 0 < q := by
        rw [heq]
        have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsep)
        positivity
      have hinv := inv_nonneg.mpr (Real.sqrt_nonneg (N * ‖x - y‖))
      have hdiff : ‖u - v‖ ≤ q := by
        rw [heq]
        linarith [norm_nonneg (x - y), hinv]
      have hdist : ‖x - y‖ ≤ q := by
        rw [heq]
        linarith [norm_nonneg (u - v), hinv]
      exact fan_hit_separation hb hb1 hpos (min_le_left _ _) (norm_nonneg _) hdist hphysical
        hb₀0 (norm_nonneg _) (hvel.trans (add_le_add_left hdiff _)) hs (by positivity) hb₀ herr


/-- Rounding the witness time down to a shorter prefix costs at most the phase
Lipschitz constant times the omitted time interval. -/
theorem fan_hit_on_replaced_prefix
    {N : ℕ} {s σ M K : ℝ} {P : GroupSystem N} {i j : Fin N}
    (hN : 1 ≤ N) (hσ0 : 0 ≤ σ) (hσs : σ ≤ s) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hshort : M * (s - σ) ≤ inner N)
    (hinner : inner N ≤ scale N / 4)
    (hbudget : 2 * (K + 1) * inner N ≤ scale N / 4)
    (hPN : P.N = N)
    (hLip : ∀ (l : Fin N) (u v : ℝ), u ∈ Icc 0 s → v ∈ Icc 0 s →
      ‖P.x l u - P.x l v‖ ≤ M * |u - v| ∧ ‖P.v l u - P.v l v‖ ≤ M * |u - v|)
    (z z' : ℝ → PhasePoint)
    (hrepl : ∀ u ∈ Icc 0 σ,
      (‖(z u).1 - P.x i u‖ ≤ K * inner N ∧ ‖(z u).2 - P.v i u‖ ≤ K * inner N) ∧
      (‖(z' u).1 - P.x j u‖ ≤ K * inner N ∧ ‖(z' u).2 - P.v j u‖ ≤ K * inner N))
    {t : ℝ} (ht : t ∈ Icc 0 s) (hwitness : P.r i j t * P.qScale i j t ≤ inner N) :
    ∃ u ∈ Icc 0 σ, fanHitScore (scale N) (z u) (z' u) < 5 * scale N := by
  let u := min t σ
  have hu : u ∈ Icc 0 σ := ⟨le_min ht.1 hσ0, min_le_right _ _⟩
  have hu' : u ∈ Icc 0 s := ⟨hu.1, hu.2.trans hσs⟩
  have hgap : |u - t| ≤ s - σ := by
    dsimp [u]
    by_cases h : t ≤ σ
    · rw [min_eq_left h, sub_self, abs_zero]
      linarith
    · rw [min_eq_right (le_of_not_ge h), abs_of_nonpos (by linarith)]
      linarith [ht.2]
  have hcost : M * |u - t| ≤ inner N := (mul_le_mul_of_nonneg_left hgap hM).trans hshort
  have bound (x y v : R3) (hxy : ‖x - y‖ ≤ K * inner N)
      (hyv : ‖y - v‖ ≤ inner N) : ‖x - v‖ ≤ (K + 1) * inner N := by
    calc
      _ ≤ ‖x - y‖ + ‖y - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by nlinarith only [hxy, hyv]
  obtain ⟨⟨hx, hv⟩, ⟨hx', hv'⟩⟩ := hrepl u hu
  have hw : ‖P.x i t - P.x j t‖ *
      min 1 (‖P.x i t - P.x j t‖ + ‖P.v i t - P.v j t‖ +
        (Real.sqrt ((N : ℝ) * ‖P.x i t - P.x j t‖))⁻¹) ≤ inner N := by
    simpa only [GroupSystem.r, GroupSystem.qScale, GroupSystem.vRel, hPN] using hwitness
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hle := fan_physical_hit_transfer hN' (by linarith : 0 ≤ K + 1) hinner hbudget
    (bound _ _ _ hx ((hLip i u t hu' ht).1.trans hcost))
    (bound _ _ _ hx' ((hLip j u t hu' ht).1.trans hcost))
    (bound _ _ _ hv ((hLip i u t hu' ht).2.trans hcost))
    (bound _ _ _ hv' ((hLip j u t hu' ht).2.trans hcost)) hw
  have hb : 0 < scale N := Real.rpow_pos_of_pos (by linarith) _
  have hscore : fanHitScore (scale N) (z u) (z' u) ≤ 4 * scale N :=
    (le_div_iff₀ (lt_min zero_lt_one
      ((Real.sqrt_pos.mpr hb).trans_le (le_max_left _ _)))).mp hle
  exact ⟨u, hu, by linarith⟩

/-- A fixed physical phase-Lipschitz bound of order `N²` gives an error below
the inner scale when the observation time is moved by one grid step. -/
theorem eventually_fan_grid_phase_error (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀, C * (N : ℝ) ^ (2 : ℕ) * timeGridStep N ≤ inner N := by
  have hexp : (-18 : ℝ) < -(1 / 2 : ℝ) + 2 * γ₀ := by linarith [γ₀_pos]
  obtain ⟨M, _, hM⟩ := eventually_const_mul_rpow_le hexp hC
  refine ⟨max 3 ⌈M⌉₊, le_max_left _ _, ?_⟩
  intro N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hMN : M ≤ (N : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have heq : (N : ℝ) ^ (2 : ℕ) * timeGridStep N = (N : ℝ) ^ (-18 : ℝ) := by
    rw [timeGridStep, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg hNpos.le,
      ← Real.rpow_add hNpos]
    congr 1
    norm_num
  rw [mul_assoc, heq]
  exact hM _ hMN



end
end CoulombR12.Fan
