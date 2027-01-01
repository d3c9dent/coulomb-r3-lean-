import CoulombR12.CycleReturns.Payment
import CoulombR12.OneKernel.Bound

/-! An integral over arbitrary admissible times with the velocity test kept inside. Include the measured inverse cost and the two-visit endpoint factor at the last step. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CycleReturns
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open Asymptotics
open CoulombR12.Tree (μ₁)
open Returns.Chart (multiplier)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n J₀ : ℕ} {N a b x y v τ ξ δ j h r R L K C β ψ T Tbar A ℓ Q G M ε : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {w : Coordinates.Range}
open CoulombR12.Tree (μ₀)
variable {q μ γ : ℝ} {U : Returns.Force T}

open UnmarkedTable (fixedP)
open OneKernel (budget W Track Admits)
open FirstEquality (power)

theorem kernel :
    ∀ᶠ n : ℕ in atTop, ∀ {a b C D E p q x L ℓ T : ℝ} {U : Returns.Force T}
      {X Y : ℝ → PhasePoint} {S : Set ℝ} {I : ℝ≥0∞},
      a ≤ b → 0 ≤ C → Track a b D X → Track a b E Y → S ⊆ Icc a b →
      (n:ℝ)^(-32*μ₁) ≤ q → q ≤ 8 →
      (∀ t ∈ S, TwoFee.Test C p q (X t - Y t) →
        Admits n μ₁ p q t ((X t).2-(Y t).2)) →
      0 ≤ L → 48*μ₁ ≤ x → U.cost ≤ L*Marks.raw n (x/2) → I ≤ power n (-x+ℓ) →
      I * ((∫⁻ t in S, W C p q X Y t) * ENNReal.ofReal
        (fixedP n μ₁ ^ 4 * multiplier U (fixedP n μ₁))) ≤
        ENNReal.ofReal (budget a b C D E * (1+L)^((3:ℝ)/2)) *
          power n (-1-x/4+ℓ+296*μ₁) := by
  filter_upwards [OneKernel.oneW,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop 1)] with
    n w nn a b C D E p q x L ℓ T U X Y S I ab cn first second sub low high test lp heavy cost inv
  have np := zero_lt_one.trans_le nn
  have bp : 0 ≤ budget a b C D E :=
    le_trans (mul_nonneg (by norm_num) (sub_nonneg.mpr ab)) (le_max_left ..)
  refine (mul_le_mul' inv (mul_le_mul' (w ab cn first second sub low high test) le_rfl)).trans ?_
  rw [power,power,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (budget a b C D E) ((1+L)^((3:ℝ)/2))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (omitted nn PaperPowers.room.1.le lp heavy cost) bp)
  exact le_of_eq (by ring)

end
end CoulombR12.CycleReturns
