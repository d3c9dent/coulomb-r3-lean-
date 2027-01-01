import CoulombR12.Inflate.Kinetic
import CoulombR12.Inflate.Series

/-! Integrate the complete Borel majorant at fixed time and position without selecting a centre measurably. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Inflate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open Passages CoulombR3.Section3 CoulombR3.Section2.Particles
variable {N Q x y d ζ C A a T R D M L K q : ℝ} {n i j k : ℕ}
    {P : GroupSystem n} {B : VlasovBackground} {e : LocalEdge P}
    {u : Graph.Settings} {E : Type} [MeasurableSpace E]
    {μ : Measure RoughPin} {f : R3 → ℝ}

def estimate (N ζ K C : ℝ) :=
  coefficient K C * N^(-(3/140:ℝ)) + coefficient K C * gain N ζ * (1-decay)⁻¹

lemma nonnegative (hp : 0 < N) (ζ K C : ℝ) : 0 ≤ estimate N ζ K C := by
  have h := coeff_nn K C
  have q := sub_pos.mpr decays.2
  unfold estimate gain
  positivity

theorem velocity (hp : 0 < N) (kp : 0 < K) (cp : 0 < C) (r : diameter K f)
    (m : Measurable f) (ζ R : ℝ) :
    (∫⁻ u, major N ζ C (f u) ∂roughPinVelocityLaw R) ≤
      ENNReal.ofReal (estimate N ζ K C) := by
  have a := test_bound kp cp r m R (tol_pos hp) (Real.rpow_nonneg hp.le (1/7:ℝ))
  rw [inside hp] at a
  have b (k : ℕ) := test_bound kp cp r m R (scale_pos hp ζ k)
    (show 0 ≤ 2/scale N ζ k by positivity [scale_pos hp ζ k])
  have y := tsum_le_tsum b
  rw [sum_fees hp ζ (coeff_nn K C)] at y
  have g : 0 ≤ gain N ζ := by unfold gain; positivity
  unfold major estimate
  have z : 0 ≤ 1-decay := (sub_pos.mpr decays.2).le
  rw [lintegral_add_left (f:=fun u => test C (tolerance N) (N^(1/7:ℝ)) (f u)) ((test_meas ..).comp m),
    lintegral_tsum (f:=fun k u => test C (scale N ζ k) (2/scale N ζ k) (f u)) (fun k => ((test_meas ..).comp m).aemeasurable),
    ENNReal.ofReal_add (by positivity [coeff_nn K C]) (by positivity [coeff_nn K C])]
  exact add_le_add a y

end
end CoulombR12.Inflate
