import CoulombR12.TwoScales.Choices

/-! All fixed per-edge fees and choice counts cost only explicit powers of log N. -/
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

def log (n : ℕ) := ENNReal.ofReal (Real.log n)
def bins := ENNReal.ofReal (6/Real.log 2 + 1)
def unitCost (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) :=
  ENNReal.ofReal (16 * (1 + TreeVolume.markFee F.base.T A.Tbar (spanR F.base w.β) A.A))
def constant (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (k : ℕ) :=
  (w.g : ℝ≥0∞)^2 * bins^4 * (unitCost F w A)^(k+2)

lemma finite : constant F w A k ≠ ⊤ := by
  unfold constant unitCost bins
  finiteness

lemma count (p : 3 ≤ (n:ℝ)) : (Spread.count n : ℝ≥0∞) ≤ bins * log n := by
  have l := Real.log_pos (by norm_num : 1 < (2:ℝ))
  rw [bins,log,← ENNReal.ofReal_mul (by positivity)]
  exact_mod_cast (ENNReal.ofReal_le_ofReal (Spread.count_le p))

lemma toll_le (p : 3 ≤ (n:ℝ)) :
    toll F w A n ≤ unitCost F w A * log n := by
  have l : 1 ≤ Real.log n := (one_lt_log_of_three_le p).le
  have q : 0 ≤ TreeVolume.markFee F.base.T A.Tbar (spanR F.base w.β) A.A := by
    unfold TreeVolume.markFee
    have b := F.base.hT
    have c := A.tp
    have t := A.ap
    have b₀ := zero_lt_one.trans_le (boundsR F.base w.β).1
    positivity
  rw [TwoFee.toll,TwoFee.fee,Spread.fee,unitCost,log,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma count_pow (p : 3 ≤ (n:ℝ))
    (m : Fintype.card Ω ≤ w.g^2 * (Spread.count n)^4) :
    (Fintype.card Ω : ℝ≥0∞) ≤ (w.g : ℝ≥0∞)^2 * (bins*log n)^4 := by
  refine (show (Fintype.card Ω : ℝ≥0∞) ≤ (w.g : ℝ≥0∞)^2 * (Spread.count n : ℝ≥0∞)^4
    by exact_mod_cast m).trans ?_
  exact mul_le_mul' le_rfl (pow_le_pow_left' (count p) _)

lemma tree_count [DecidableEq I] (p : 3 ≤ (n:ℝ)) (card : Fintype.card I ≤ k) :
    (Fintype.card (Index n I) : ℝ≥0∞) ≤ (bins * log n)^(2*k) := by
  have a : 1 ≤ (Spread.count n : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ Spread.count n by unfold Spread.count;omega)
  rw [TwoScales.index_size,Nat.cast_pow]
  exact (pow_le_pow_right' a (Nat.mul_le_mul_left _ card)).trans (pow_le_pow_left' (count p) _)

lemma toll_pow (p : Available F w A n) (m₀ : m ≤ k) :
    (toll F w A n)^(m+2) ≤ (unitCost F w A * log n)^(k+2) :=
  (pow_le_pow_right' (TwoFee.fee_one p.sample) (Nat.add_le_add_right m₀ 2)).trans
    (pow_le_pow_left' (toll_le p.sample.big) _)

end
end CoulombR12.TwoPowers
