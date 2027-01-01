import CoulombR12.DominantDetails.Actual
import CoulombR12.LargeDeflection.Ready

/-! Absolute initial strip with its half-open endpoints and the exact effective-number identity. The estimate integrates the date, without a stopping-time conditional law. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.DominantDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open LargeDeflection
open Returns (Threshold Weights)
variable {n : ℕ} {a T N Q D W M d β τ δ η c q h : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {F : FlowData a T}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {cal : Calibration F.base} {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}

open ScatterPrice (switched Carries)
open TreeVolume (infR)

def initial (N : ℝ) := N^(-(1/3000:ℝ))

theorem identity (np : 0 < N) :
    initial N * q^3 / h = N^(-1-1/3000:ℝ) * effective N q / h := by
  unfold initial effective
  rw [show (-1-1/3000:ℝ) = -(1/3000:ℝ)-1 by ring,Real.rpow_sub_one np.ne']
  field_simp

theorem decay (nn : 1 ≤ N) (qn : 0 ≤ q) (qu : q ≤ 1)
    (hl : N^(1-δ) ≤ h) :
    initial N * q^3 / h ≤ N^(-1-1/3000+δ:ℝ) := by
  have np := zero_lt_one.trans_le nn
  have hp := (Real.rpow_pos_of_pos np _).trans_le hl
  rw [div_le_iff₀ hp]
  refine (mul_le_of_le_one_right (Real.rpow_nonneg np.le _) (pow_le_one₀ qn qu)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [←Real.rpow_add np]
  exact le_of_eq (by congr 1;ring)

variable {Y : Set KeplerVolume.Sample} {r : ℝ}
theorem initial_strip (nn : 3 ≤ (n:ℝ)) (size : infR F.base w.β / n ≤ 1)
    (qp : 0 < q) (hp : 0 < h)
    (all : ∀ y ∈ Y, Carries F S n cal w A M q h r D y ∧ y.2.1 ∈ Ico 0 (initial n)) :
    switched F.base w A n q h Y ≤ ENNReal.ofReal
      (earlyRate cal w A M / (F.base.T+A.Tbar) * Real.log n * (initial n*q^3/h)) := by
  have tp := add_pos F.base.hT A.tp
  have pos : 0 ≤ initial n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  refine (ScatterPrice.strip (Y:=Y) (s:=0) (t:=initial n) nn size qp hp
    (div_nonneg pos tp.le) (by rw [sub_zero,mul_div_cancel₀ _ tp.ne'])
    (fun y hy => ⟨(all y hy).1,Ico_subset_Icc_self (all y hy).2⟩)).trans_eq ?_
  unfold earlyRate
  congr 1
  ring

theorem fixed_strip (S : Threshold W₀ (Initial.law F.extended)) (cal : Calibration F.base)
    (w : Coordinates.Range) (A : Graph.Settings) (M : ℝ) (ep : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {q h r D : ℝ} {Y : Set KeplerVolume.Sample},
      0 < q → q ≤ 1 → (n:ℝ)^(1-η/2) ≤ h →
      (∀ y ∈ Y, Carries F S n cal w A M q h r D y ∧ y.2.1 ∈ Ico 0 (initial n)) →
      switched F.base w A n q h Y ≤ ENNReal.ofReal ((n:ℝ)^(-1-1/3000+η:ℝ)) := by
  have tp := add_pos F.base.hT A.tp
  let C := earlyRate cal w A M / (F.base.T+A.Tbar)
  have cn : 0 ≤ C := div_nonneg (early_nn ..) tp.le
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_log_lt_power (half_pos ep) (by positivity : 0 < C+1)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (infR F.base w.β),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop 3] with n z size nn q h r D Y qp qu hl all
  have one : 1 ≤ (n:ℝ) := by linarith
  have np := zero_lt_one.trans_le one
  have ln := Real.log_nonneg one
  refine (initial_strip nn ((div_le_one np).mpr size) qp
    ((Real.rpow_pos_of_pos np _).trans_le hl) all).trans (ENNReal.ofReal_le_ofReal ?_)
  have b : C * Real.log n ≤ (n:ℝ)^(η/2) :=
    (mul_le_mul_of_nonneg_right (by linarith : C ≤ C+1) ln).trans z.le
  apply le_trans (mul_le_mul b (decay one qp.le qu hl)
    (by unfold initial;positivity [show 0 < h from (Real.rpow_pos_of_pos np _).trans_le hl])
    (by positivity))
  rw [←Real.rpow_add np]
  exact le_of_eq (by congr 1;ring)

end
end CoulombR12.DominantDetails
