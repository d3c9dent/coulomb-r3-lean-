import CoulombR12.TwoPowers.Product

/-! Summing the fixed tree bins costs at most another 2k powers of the logarithm in both regimes. -/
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

/-- Summing over the true tree bins occurs outside the local integral.
No common reference law is needed across different tree choices. -/
lemma tree_sum [DecidableEq I] (np : 3 ≤ (n:ℝ)) (card : Fintype.card I ≤ k)
    (b j : Index n I → ℝ≥0∞)
    (h : ∀ x, b x ≤ C * log n ^ m * Z * j x) :
    (∑ x, b x) ≤ (bins^(2*k) * C) * log n ^ (2*k+m) * Z * ⨆ x, j x := by
  refine le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    (h i).trans (mul_le_mul' le_rfl (le_iSup j i)))) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine (mul_le_mul' (tree_count np card) le_rfl).trans_eq ?_
  rw [pow_add (log n) (2*k) m,mul_pow]
  ring

lemma tree_finite (c : C ≠ ⊤) : bins^(2*k) * C ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) c

def lowerConstant (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (k : ℕ) :=
  bins^(2*k) * constant F w A k

def upperConstant (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (k : ℕ) (C : ℝ≥0∞) := bins^(2*k) * (C * constant F w A k)

lemma lower_fin : lowerConstant F w A k ≠ ⊤ := tree_finite finite
lemma upper_fin (c : C ≠ ⊤) : upperConstant F w A k C ≠ ⊤ :=
  tree_finite (ENNReal.mul_ne_top c finite)

lemma sum_low (p : Available F w A n) (card : Fintype.card r.J.verts ≤ k)
    (b j : Index n (Core r.q r.J) → ℝ≥0∞)
    (h : ∀ x, b x ≤ constant F w A k * log n ^ (k+6) * power n w μ₀ * j x) :
    (∑ x, b x) ≤ lowerConstant F w A k * log n ^ (3*k+6) * power n w μ₀ * ⨆ x, j x := by
  rw [show 3*k+6 = 2*k+(k+6) by omega]
  exact tree_sum p.sample.big ((TwoScales.core_size r).trans card) b j h

lemma sum_high (g : Mount r) (p : Available F w A n) (card : Fintype.card r.J.verts ≤ k)
    (b j : Index n (Others g.slot) → ℝ≥0∞)
    (h : ∀ x, b x ≤ (C * constant F w A k) * log n ^ (k+9) * power n w μ₁ *
      inverse n M * ENNReal.ofReal (Q^2) * j x) :
    (∑ x, b x) ≤ upperConstant F w A k C * log n ^ (3*k+9) * power n w μ₁ *
      inverse n M * ENNReal.ofReal (Q^2) * ⨆ x, j x := by
  rw [show 3*k+9 = 2*k+(k+9) by omega]
  simp only [mul_assoc _ (power n w μ₁) (inverse n M),
    mul_assoc _ (power n w μ₁ * inverse n M) (ENNReal.ofReal (Q^2))] at h ⊢
  exact tree_sum p.sample.big ((TwoScales.others_size g).trans card) b j h

end
end CoulombR12.TwoPowers
