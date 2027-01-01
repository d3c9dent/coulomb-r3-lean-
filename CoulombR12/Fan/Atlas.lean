import CoulombR12.Fan.Bulk

/-! Endpoint directory and simultaneous physical replacements on the full closed prefix including its zero-length discretization. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000

set_option maxHeartbeats 4300000 in
theorem atlas (B : IntervalBackground) :
    ∃ (K : ℝ) (C4 : ℕ), 1 ≤ K ∧ ∀ A₀ Cstar Cprobe : ℝ,
      0 < A₀ → 0 < Cstar → 0 < Cprobe →
      ∀ᶠ n : ℕ in atTop, ∃ (m : ℕ) (entry : Fin m → FanEndpointPair),
        (m:ℝ) ≤ (n:ℝ)^(C4:ℝ) ∧ (∀ i, Net B n (entry i)) ∧ Cover B A₀ Cstar Cprobe K n entry := by
  classical
  let kmax := bulkKStar β₀
  obtain ⟨D, C4, Ndir, hD, hNdir, hdir⟩ := fan_uniform_endpoint_directory B.toVlasovBackground kmax
  let K := max D (1 + B.L0)
  have hK : 1 ≤ K := (by linarith [B.hL0] : 1 ≤ 1 + B.L0).trans (le_max_right ..)
  refine ⟨K,C4,hK,?_⟩
  intro A₀ Cstar Cprobe hA₀ hCstar hCprobe
  have hβγ : β₀ < γ₀ := by unfold β₀; linarith [γ₀_pos]
  have hγ : γ₀ < 1 / 20 := by norm_num [γ₀]
  obtain ⟨C1, Ctrue, hC1, _hCtrue, Nbulk, hbulk⟩ :=
    proposition_bulk_proof.{0} B.toVlasovBackground β₀ γ₀ β₀_pos hβγ hγ
      Cstar hCstar A₀ hA₀ Cprobe hCprobe
  obtain ⟨Nrem, _, hremSmall⟩ := eventually_fan_remainder_le_inner C1 hC1.le
  obtain ⟨Nsmall, _, hsmall⟩ := eventually_fan_bulk_small C1 hC1.le
  obtain ⟨Npos, _, hpos⟩ := eventually_fan_nonexceptional_position.{0} C1 hC1.le B.toVlasovBackground
  let R := max 1 (TestGroup.gmConst kmax 1 B.C0 B.Emax)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨Nhit, _, hhit⟩ := eventually_fan_hit_small (2 * (K + 1)) (by positivity)
  let Cphase := max R (R ^ 2)
  obtain ⟨Ngrid, _, hgrid⟩ := eventually_fan_grid_phase_error Cphase (le_trans hR.le (le_max_left ..))
  let Npresent := Classical.choose (fan_physical_present_hit.{0} B.toVlasovBackground A₀ hA₀ kmax)
  filter_upwards [eventually_ge_atTop Ndir,eventually_ge_atTop Nbulk,eventually_ge_atTop Nrem,
    eventually_ge_atTop Nsmall,eventually_ge_atTop Npos,eventually_ge_atTop ⌈Nhit⌉₊,
    eventually_ge_atTop Ngrid,eventually_ge_atTop Npresent] with N hd hnb hnr hns hnp hnh hng hpresent
  have hN3 := hNdir.trans hd
  obtain ⟨M, entry, hM, hentry, hcover⟩ := hdir N hd
  have hrpow : (M : ℝ) ≤ (N : ℝ) ^ (C4 : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hM
  refine ⟨M, entry, hrpow, hentry, ?_⟩
  intro ω P hSupport hSep0 hProbe hP harm htree i j
  let s := P.t₁
  let S := trial B N
  change IsPhysicalSystem B.toVlasovBackground S ω s P at hP
  have hPN := (isPhysical_facts hP).2.2.2.2.1
  have hs : s ∈ Icc 0 B.T := ⟨hP.1, hP.2.1⟩
  let G := bulkStrongGraph P B.T A₀ β₀
  obtain ⟨hcomp, hgroups, hrem, _⟩ := hbulk N hnb S ω s P hP hSupport hSep0 hProbe
    (fan_bulk_tree hPN htree) harm
  have hs1 := hs.2.trans B.hT_le_one
  have hgroups' (σ : ℝ) (hσ : σ ∈ Icc 0 s) (U) (hU : IsUnionOfOneOrTwoStrongComponents G U) :
      FormsBulkTestGroupOn B.toVlasovBackground P σ kmax U :=
    formsBulkTestGroupOn_prefix_of_remainderBound hP hN3 hσ.1 hσ.2 G hU hcomp hC1.le
      (fun i A ha t ht₀ ht => hrem i A ha t ht₀ (ht.trans hσ.2))
      (hsmall N hns σ hσ.1 (hσ.2.trans hs1)) hSupport hSep0
  have hrem' (i j l : Fin N) (hl : l ∈ bulkStrongComponent G i ∪ bulkStrongComponent G j)
      (t : ℝ) (ht : t ∈ Icc 0 s) :
      ‖bulkRemainderIntegral B.toVlasovBackground P l
        ((bulkStrongComponent G i ∪ bulkStrongComponent G j).erase l) t‖ ≤ inner N :=
    (hrem l _ (erase_union_mem_admissible G _ i j hl hcomp) t ht.1 ht.2).trans
      (hremSmall N hnr t ⟨ht.1, ht.2.trans hs1⟩)
  obtain ⟨r, hσ, hgap, hid, hphase⟩ :=
    fan_physical_endpoints_in_catalog (by omega : 1 ≤ N) hs hPN entry hcover hgroups' hrem' i j
  obtain ⟨hspeed, hsep⟩ := fan_bulk_speed_sep B.toVlasovBackground P hPN (R:=R) (le_max_right ..) hgroups
  let Mlip := max R ((R * (N : ℝ)) ^ 2)
  have hMlip : 0 ≤ Mlip := by dsimp [Mlip]; positivity
  have hLip := fan_physical_phase_lipschitz hP (by omega) hR hspeed hsep
  have hMul : Mlip ≤ Cphase * (N : ℝ) ^ (2 : ℕ) := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    dsimp [Mlip]
    refine max_le ?_ ?_
    · have hcp : 0 ≤ Cphase := hR.le.trans (le_max_left ..)
      exact (le_max_left ..).trans (le_mul_of_one_le_right hcp (one_le_pow₀ hN1))
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  have hbudget := hhit N ((Nat.le_ceil _).trans (by exact_mod_cast hnh))
  have hshort : Mlip * (s - (entry r).time) ≤ inner N :=
    ((mul_le_mul hMul hgap.le (sub_nonneg.mpr hσ.2) (by positivity)).trans (hgrid N hng))
  have hKmul : D * inner N ≤ K * inner N :=
    mul_le_mul_of_nonneg_right (le_max_left ..) (inner_pos (by positivity)).le
  obtain ⟨f, hfne, hfmax⟩ := exists_offDiag_maximizer (by omega : 2 ≤ N) (bulkWeight P B.T A₀)
  have hchar (l : Fin N) (hl : ∀ u ≠ l, bulkWeight P B.T A₀ l u ≤ (N : ℝ) ^ β₀)
      (t : ℝ) (ht : t ∈ Icc 0 (entry r).time) :
      ‖S.Y l t ω - P.x l t‖ ≤ K * inner N ∧ ‖S.U l t ω - P.v l t‖ ≤ K * inner N := by
    have hx (u : ℝ) (hu : u ∈ Icc 0 s) : ‖P.x l u - S.Y l u ω‖ ≤ inner N :=
      hpos hnp hP hs.1 le_rfl hcomp hrem hSupport hSep0 hA₀ f hfne hfmax
        (fun i j hg => hg.2) l u hu (hl _ (hfne l))
    have ht' := Icc_subset_Icc le_rfl hσ.2 ht
    have hadm : IsBulkAdmissible G (bulkK0 β₀) l ∅ := by
      refine ⟨by simp, ?_, ?_⟩
      · intro u hu
        exact False.elim ((not_lt.mpr (hl u hu.1.symm)) (hPN ▸ hu.2))
      · simp only [Finset.card_empty]
        have hK0 : 0 < bulkK0 β₀ := Nat.ceil_pos.mpr (div_pos (by norm_num) β₀_pos)
        omega
    have hre := (hrem l ∅ hadm t ht'.1 ht'.2).trans (hremSmall N hnr t ⟨ht'.1, ht'.2.trans hs1⟩)
    have hb : 0 ≤ inner N := (inner_pos (by positivity)).le
    have hv := fan_nonexceptional_velocity hP l ht' hb
      (fun u hu => hx u (Icc_subset_Icc le_rfl ht'.2 hu)) hre
    rw [norm_sub_rev] at hv
    have hgain : inner N ≤ K * inner N := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hb
    refine ⟨?_, hv.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hb)⟩
    rw [norm_sub_rev]
    exact (hx t ht').trans hgain
  refine ⟨r,hσ.2,hid,?_,?_,hchar,?_⟩
  · intro t ht
    simp only [left,FanEndpointPair.clampedPhase,fanClamp_eq ht]
    exact ⟨((hphase t ht).1).trans hKmul, ((hphase t ht).2.1).trans hKmul⟩
  · intro t ht
    simp only [right,FanEndpointPair.clampedPhase,fanClamp_eq ht]
    exact ⟨((hphase t ht).2.2.1).trans hKmul, ((hphase t ht).2.2.2).trans hKmul⟩
  · intro l u hv X Z hx hz
    obtain ⟨t,ht,hw⟩ := (Classical.choose_spec
      (fan_physical_present_hit.{0} B.toVlasovBackground A₀ hA₀ kmax)).2
      hpresent hP hgroups _ _ hv.1 hv.2
    exact fan_hit_on_replaced_prefix (by omega) hσ.1 hσ.2 hMlip (zero_le_one.trans hK)
      hshort hbudget.1 hbudget.2 hPN hLip X Z (fun a ha => ⟨hx a ha,hz a ha⟩) ht hw

end
end CoulombR12.Fan
