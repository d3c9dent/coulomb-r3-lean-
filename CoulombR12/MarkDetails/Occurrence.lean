import CoulombR12.MarkDetails.Payment
import CoulombR12.ScatterPrice.Theorem

/-! Uniform bound for the switched measure times the remaining tree discount, before summing the finite list of marked returns. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.MarkDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open CoreEstimate (Match)
open Returns (Threshold Weights)
variable {n : ℕ} {a T N Q D W M d β τ δ η c q h μ v b U X C t p L R : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {F : FlowData a T}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {cal : Calibration F.base} {f : Profile P e.left e.right}

open ScatterPrice (Observed switched)
variable {W₀ : Weights} {ξ : ℝ}

theorem test_M (S : Threshold W₀ (Initial.law F.extended))
    (ret : Returns.returnCondition W₀ F.toDensity) (cal : Calibration F.base)
    (w : Coordinates.Range) (A : Graph.Settings) (mp : 0 ≤ M)
    (cp : 0 < c) (safe : LaunchCost.Safe F S c) (xp : 0 < ξ) (ep : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ x b v τ C q h : ℝ, 0 < q → q ≤ 1 →
    (n:ℝ)^ξ ≤ h → (n:ℝ)^x ≤ 2*h →
    ∀ Y : Set KeplerVolume.Sample, (∀ y ∈ Y, Observed F S n cal w A M c q h
      (hit n q C v) (outside n b τ) y) →
    switched F.base w A n q h Y * ENNReal.ofReal ((n:ℝ)^(-b)) ≤
      ENNReal.ofReal (4*(C^2+1)*(n:ℝ)^(budget x b v τ+η)) := by
  filter_upwards [(ScatterPrice.lemma_jump_ii S ret cal w A mp cp safe).2
    ξ η xp ep,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop 1]
      with n cost nn x b v τ C q h qp qu hl lo Y all
  have np := zero_lt_one.trans_le nn
  have hp := (Real.rpow_pos_of_pos np _).trans_le hl
  have u := cost q h _ _ qp hl (show 0 ≤ outside n b τ by unfold outside;positivity) Y all
  rw [←ScatterPrice.formula np qp] at u
  refine (mul_le_mul_left u _).trans ?_
  rw [←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc ((n:ℝ)^η),mul_assoc ((n:ℝ)^η)]
  exact (mul_le_mul_of_nonneg_left (price nn qp qu lo) (by positivity)).trans_eq
    (by rw [Real.rpow_add np];ring)

end
end CoulombR12.MarkDetails
