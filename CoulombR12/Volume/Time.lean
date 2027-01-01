import CoulombR3.Section3.VolumeTime

/-! Borel density of the true prefix pulse, with the new negative-time length independent of the background. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Volume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open TreeVolume (samplePin samplePin_meas rate rate_meas rate_fin timeLaw timeRate
  motion_true window_eq init_eq out_eq band phaseDiff start factor)
variable {n : ℕ} {P : GroupSystem n} {τ : State n → ℝ}

def density (B : VlasovBackground) (a A : ℝ) (τ : State n → ℝ) (i j : Fin n)
    (p : State n × ℝ) :=
  ENNReal.ofReal (n:ℝ)⁻¹ *
    rate n a (blockLen B.T n) A (τ p.1) (samplePin i j p)

lemma density_meas (p : 0 < (n:ℝ)) (B : VlasovBackground) (a A : ℝ) (m : Measurable τ)
    (i j : Fin n) : Measurable (density B a A τ i j) :=
  measurable_const.mul (rate_meas _ _ _ _ (samplePin_meas p i j) (m.comp measurable_fst))

lemma density_fin (B : VlasovBackground) (a A : ℝ) (τ : State n → ℝ) (i j : Fin n)
    (p : State n × ℝ) : density B a A τ i j p ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (rate_fin _ _ _ _ _ _)

theorem time_measure (h : Physical P) (u : P.t₁ ≤ 1) (B : VlasovBackground)
    (a A : ℝ) (e : τ (history P 0) = P.t₁) (i j : Fin n) :
    volume.withDensity (fun t => density B a A τ i j (history P 0,t)) =
      P.pulseWeightMeasure i j B.T a A := by
  rw [GroupSystem.pulseWeightMeasure,← timeLaw,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext t
  simp only [Pi.smul_apply,smul_eq_mul,timeRate,Pi.add_apply,indicator,density,samplePin,rate,
    factor,e,← h.size]
  rw [mul_left_comm, mul_add]
  congr 2
  · by_cases g : t ≤ 0
    · rw [motion_true h u _ (g.trans h.nn),max_eq_right g,← window_eq]
      change _ * (if t ∈ Icc (-band P.N a (phaseDiff P i j 0)) 0 then
        ENNReal.ofReal (start P.N a (phaseDiff P i j 0)) else 0) = _
      split <;> simp only [mul_zero,← ENNReal.ofReal_mul (inv_nonneg.mpr P.hN.le),init_eq,window_eq]
    · simp [mem_Icc,g]
  · split
    next m =>
      rw [motion_true h u t m.2,max_eq_left m.1.le,← ENNReal.ofReal_mul (inv_nonneg.mpr P.hN.le)]
      exact congrArg _ (out_eq P i j B.T t)
    simp

end
end CoulombR12.Volume
