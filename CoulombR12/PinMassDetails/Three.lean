import CoulombR12.PinMassDetails.Initial

/-! All three integrals have one finite bound chosen before N, the initial cap, the time block and its restriction. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.PinMassDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.FreePin
variable {N c l R a : ℝ}
set_option synthInstance.maxSize 8192

open DensityDetails

theorem three (hc : 0 < c) (hr : 1 ≤ R) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (N a l : ℝ), 3 ≤ N → c/N ≤ R → 0 < a → 0 < l →
    ∀ J : Set ℝ, volume J ≤ ENNReal.ofReal l →
      (∫⁻ _t in J, ∫⁻ p in phase N c R, ENNReal.ofReal (W N ‖p.1‖ ‖p.2‖)
        ∂(volume.prod volume)) ≤ ENNReal.ofReal (l * Real.log N) * C ∧
      spatial N c R l J ≤ C ∧ FreePin.neg N c R a univ ≤ C := by
  let X := ENNReal.ofReal (K c R) * integralV R
  let Y := V R * volume (FreePin.ball R)
  let Z := ENNReal.ofReal (R^2) * V R * extra R
  have hx : X < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (factor_finite R)
  have hy : Y < ⊤ := ENNReal.mul_lt_top (V_fin R) measure_closedBall_lt_top
  have hz : Z < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (V_fin R)) (extra_finite R)
  refine ⟨max X (max Y Z),max_lt hx (max_lt hy hz),?_⟩
  intro N a l hn hs ha hl J hj
  refine ⟨(main_block hn hc hr hs J hj).trans ?_,
    (second hl J hj).trans ((le_max_left Y Z).trans (le_max_right _ _)),
    (third (by linarith) hc hr ha).trans ((le_max_right Y Z).trans (le_max_right _ _))⟩
  rw [ENNReal.ofReal_mul hl.le, ENNReal.ofReal_mul (K_nn c R)]
  apply le_trans _ (mul_le_mul_right (le_max_left X (max Y Z)) _)
  unfold X
  exact le_of_eq (by ac_rfl)

end
end CoulombR12.PinMassDetails
