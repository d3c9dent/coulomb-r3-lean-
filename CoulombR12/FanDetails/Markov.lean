import CoulombR12.Fan.One

/-! Markov's inequality through the unscaled expectation of the actual contact test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.FanDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Fan
set_option synthInstance.maxSize 8192

open scoped Initial

def bill (B : IntervalBackground) (X V : ℝ → R3) (s b Q C : ℝ) :=
  (∫⁻ z, fanEdgeTest B.toVlasovBackground X V s b Q C z ∂(Initial.law B)).toReal

theorem markov (B : IntervalBackground) (X V : ℝ → R3)
    (hX : Measurable X) (hV : Measurable V) {s b Q C : ℝ}
    (hs : s ≤ B.T) (hb : 0 < b) (hQ : 0 < Q) (hC : 0 < C) :
    (Initial.law B).real {z | ENNReal.ofReal ((b ^ 2)⁻¹) ≤
      fanEdgeTest B.toVlasovBackground X V s b Q C z} ≤ b^2 * bill B X V s b Q C ∧
      bill B X V s b Q C ≤ B.Cf * unitBallVolumeR3 ^ 2 * C ^ 6 * Q ^ 2 := by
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
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin'
  constructor
  · have a := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) hmark
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg b)] at a
    exact a
  · have a := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin'
    have c := B.hCf
    rw [ENNReal.toReal_ofReal (by positivity)] at a
    exact a

end
end CoulombR12.FanDetails
