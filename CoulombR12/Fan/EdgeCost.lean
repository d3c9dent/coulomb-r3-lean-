import CoulombR3.Section2.FanEdgeTests
import CoulombR12.Kernels.Single

/-! One encounter, with a cap on clipped speed. The dyadic list scales with the cap, so its second moment costs the square of the cap. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000

theorem large (B : IntervalBackground) (X V : ℝ → R3)
    (hX : Measurable X) (hV : Measurable V) {s b Q C : ℝ}
    (hs : s ≤ B.T) (hb : 0 < b) (hQ : 0 < Q) (hC : 0 < C) :
    (phaseDensity (B.f 0)).real {z | ENNReal.ofReal ((b ^ 2)⁻¹) ≤
      fanEdgeTest B.toVlasovBackground X V s b Q C z} ≤
      B.Cf * unitBallVolumeR3 ^ 2 * C ^ 6 * b ^ 2 * Q ^ 2 := by
  let f := fanEdgeTest B.toVlasovBackground X V s b Q C
  have hswap : Measurable (fun a : PhasePoint × ℝ => (a.2, a.1)) :=
    measurable_snd.prodMk measurable_fst
  have hf : Measurable f := fan_WTest_measurable _ _ _ _ (hX.comp measurable_snd)
    (hV.comp measurable_snd) (measurable_fst.comp (B.hΦ_joint.comp hswap))
    (measurable_snd.comp (B.hΦ_joint.comp hswap))
  have hJ : Icc (0 : ℝ) s ⊆ Icc (-B.Tbar) B.T :=
    Icc_subset_Icc (by linarith [B.hTbar]) hs
  have heq (z : PhasePoint) :
      f z = WTest (Icc 0 s) C (b / Q) Q X V
        (fun t => (B.Ψ 0 t z).1) (fun t => (B.Ψ 0 t z).2) := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    have ht' := Icc_subset_Icc (le_refl (0 : ℝ)) hs ht
    simp only [WIntegrand, B.hΨ_zero t ht' z]
  have hlin : ∫⁻ z, f z ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C ^ 6 * Q ^ 2) * volume (Icc 0 s) := by
    simp_rw [heq]
    exact B.lemma_2_2_Wone measurableSet_Icc hJ hC (div_pos hb hQ) hQ hX hV
  have hvol : volume (Icc (0 : ℝ) s) ≤ 1 := by
    rw [Real.volume_Icc, sub_zero, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hs.trans B.hT_le_one)
  have hmark := fan_markov_ennreal (phaseDensity (B.f 0)) hf (inv_pos.mpr (pow_pos hb 2))
  rw [inv_inv] at hmark
  have hlin' : ∫⁻ z, f z ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C ^ 6 * Q ^ 2) := by
    refine hlin.trans ?_
    exact mul_le_of_le_one_right' hvol
  have hbound := hmark.trans (mul_le_mul_of_nonneg_left hlin'
    (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (b ^ 2) from bot_le))
  rw [← ENNReal.ofReal_mul (sq_nonneg b)] at hbound
  have hnonneg : 0 ≤ b ^ 2 * (B.Cf * unitBallVolumeR3 ^ 2 * C ^ 6 * Q ^ 2) := by
    have := B.hCf
    positivity
  have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal hnonneg] at hm
  exact hm.trans_eq (by ring)

theorem capped {b u : ℝ} (hb : 0 < b) (hu : 0 < u) (h : Real.sqrt b ≤ u) (hu1 : u ≤ 1) :
    ∃ (n : ℕ) (Q : Option (Fin n) → ℝ),
      (∀ a, Q a ∈ Icc (Real.sqrt b) 1) ∧
      (∀ v ∈ Icc (Real.sqrt b) u, ∃ a, Q a / 2 < v ∧ v ≤ Q a) ∧
      (∑ a, b ^ 3 / Q a) ≤ 3 * (b ^ 2 * Real.sqrt b) ∧
      (∑ a, Q a ^ 2) ≤ 3 * u ^ 2 := by
  have hu2 : b / u^2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact (Real.sq_sqrt hb.le).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg b) h 2)
  obtain ⟨n,Q,_,r,c,s,l⟩ := fan_edge_dyadic_scales (by positivity : 0 < b/u^2) hu2
  rw [Real.sqrt_div hb.le,Real.sqrt_sq hu.le] at r c s
  refine ⟨n,fun a => u * Q a,fun a => ⟨?_,?_⟩,?_,?_,?_⟩
  · dsimp only; rw [mul_comm,←div_le_iff₀ hu]
    exact (r a).1
  · exact (mul_le_of_le_one_right hu.le (r a).2).trans hu1
  · intro v hv
    obtain ⟨a,i,j⟩ := c (v/u)
      ⟨div_le_div_of_nonneg_right hv.1 hu.le,(div_le_one hu).mpr hv.2⟩
    rw [lt_div_iff₀ hu] at i
    exact ⟨a,by linarith,by dsimp only; rw [mul_comm]; exact (div_le_iff₀ hu).mp j⟩
  · have e (a) : b^3/(u*Q a) = u^5 * ((b/u^2)^3/Q a) := by
      have := (lt_of_lt_of_le (div_pos (Real.sqrt_pos.mpr hb) hu) (r a).1).ne'
      field_simp
    simp_rw [e,←Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ u^5)).trans_eq ?_
    field_simp
  · simp_rw [mul_pow,←Finset.mul_sum]
    rw [mul_comm 3]
    exact mul_le_mul_of_nonneg_left l (sq_nonneg _)

end
end CoulombR12.Fan
