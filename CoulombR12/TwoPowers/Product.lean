import CoulombR12.TwoPowers.Constants

/-! Exact loss exponents with at most k+6 or k+9 powers of the logarithm for a fixed tree choice. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoPowers
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TreeVolume Restoration
open Spread Anchor
open TwoChords
open TwoChords.Paper (Slots clocks realPhase deposit)
open TwoChords.Residence (thick)
open TwoFee
open TwoIntegral (History Scales Supported)
open CoulombR12.Tree (μ₀ μ₁)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
open TwoChords.CoreGraph
open TwoSheet
open TwoIntegral (Integrand rest mem_rest viewed allFree)
open Specification (Route Seat Core twig)
open VelocityTest (name code)
open TwoWeights (eligible Pick select Source)
open TwoLayout (cycle positions aside graph tips chosen)
open TwoIntegral (History)
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
open TwoChords.Residence (base)
open Spread (PairBin)
set_option synthInstance.maxSize 900
variable {n k : ℕ} {a σ H D d μ M Q R δ t ℓ Y : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ}
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {B : SimpleGraph V}
    {s : Slots B (I ⊕ Fin 2)} {y : PhasePoint}
    {U : Full n} {r : Route w U} {g : Mount r}
open TwoScales (Index Codes Table)
open TwoWeights (amount loss)
variable {m t₀ : ℕ} {Z C J : ℝ≥0∞} {Ω : Type} [Fintype Ω] {X : ℝ}
    {a₀ : Index n I} {r₀ : I → Bool}

/-- The two density powers and the allowed inverse tree price from eq:twofactor. -/
def power (n : ℕ) (w : Coordinates.Range) (μ : ℝ) :=
  ENNReal.ofReal ((n:ℝ)^(-2+24*μ+8*w.α+TwoWeights.loss w))
def inverse (n : ℕ) (M : ℝ) := ENNReal.ofReal ((n:ℝ)^(-M))

lemma combine (np : 0 < (n:ℝ)) :
    amount n w M * ENNReal.ofReal ((n:ℝ)^(-2+24*μ+8*w.α)) =
      power n w μ * inverse n M := by
  rw [TwoWeights.amount,power,inverse,←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity),←Real.rpow_add np,←Real.rpow_add np]
  congr 2
  ring

lemma common (p : Available F w A n) (s : m ≤ k)
    (l : Fintype.card Ω ≤ w.g^2 * (Spread.count n)^4) :
    amount n w M * (Fintype.card Ω : ℝ≥0∞) * cost F w A n m μ ≤
      constant F w A k * (log n)^(k+6) * power n w μ * inverse n M := by
  have np : 0 < (n:ℝ) := by linarith [p.sample.big]
  rw [TwoSheet.cost]
  refine (mul_le_mul' (mul_le_mul' le_rfl (count_pow p.sample.big l))
    (mul_le_mul' (toll_pow p s) le_rfl)).trans_eq ?_
  rw [mul_assoc _ (power n w μ),←combine np,constant,mul_pow,mul_pow,
    show k+6 = 4 + (k+2) by omega,pow_add (log n) 4 (k+2)]
  ring

lemma low (p : Available F w A n) (s : m ≤ k)
    (l : Fintype.card Ω ≤ w.g^2 * (Spread.count n)^4) :
    amount n w 0 * (Fintype.card Ω : ℝ≥0∞) * cost F w A n m μ₀ * J ≤
      constant F w A k * (log n)^(k+6) * power n w μ₀ * J := by
  have b := common (M:=0) (μ:=μ₀) p s l
  simp only [inverse,neg_zero,Real.rpow_zero,ENNReal.ofReal_one,mul_one] at b
  exact mul_le_mul' b le_rfl

lemma high (p : Available F w A n) (s : Fintype.card r.J.verts ≤ k)
    (l : Fintype.card Ω ≤ w.g^2 * (Spread.count n)^4) :
    amount n w M * (Fintype.card Ω : ℝ≥0∞) * TwoUpper.prefactor F w A g C Q * J ≤
      (C * constant F w A k) * (log n)^(k+9) * power n w μ₁ * inverse n M *
        ENNReal.ofReal (Q^2) * J := by
  have b := common (M:=M) (μ:=μ₁) p ((TwoScales.others_size g).trans s) l
  have l₁ : 0 ≤ Real.log n := zero_le_one.trans (one_lt_log_of_three_le p.sample.big).le
  rw [TwoUpper.prefactor,TwoUpper.price,mul_left_comm (amount n w M * _),
    ENNReal.ofReal_pow l₁,show k+9 = k+6+3 by omega,pow_add]
  unfold log at *
  refine (mul_le_mul' (mul_le_mul' le_rfl b) le_rfl).trans_eq ?_
  ac_rfl

end
end CoulombR12.TwoPowers
