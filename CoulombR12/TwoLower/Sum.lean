import CoulombR12.TwoLower.Charge

/-! Summing over the retained chords and the two chord scale bins under a fixed tree law. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoLower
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
variable {n k : ℕ} {a σ H d μ M Q R δ t ℓ Y : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ}
    {U : Full n} {r : Route w U} {c : Pick r} {g : Mount r}
    {I : Type} [Fintype I] {B : SimpleGraph r.J.verts}
    {b : Deck B I (TwoFee.gate F w H)}
    {p : I → RoughPin} {φ : Fin 2 → ℝ} {z : TwoWeights.omitted r → ℝ}
    {L : r.J.verts → ℝ → PhasePoint} {v : TreeVolume.Times r.q}
    {Z : r.J.verts → PhasePoint} {τ : Sym2 r.J.verts → ℝ}
variable {h₀ : History F w A n μ₀} {p₀ : Seat r}
    {b₀ : Deck (graph p₀ c) (Core r.q r.J) (TwoFee.gate F w H)}
    {y₀ : Config (Core r.q r.J)}
open TwoObserved (joint Low Fixed)
open TwoIntegral (lowIntegral delay)
open TwoWeights (localFactor amount event)
variable {D : ℝ} {K : Set (Joint r.J.verts)} {T : Set (Pins.Times n)}

/-- The finite sum and Tonelli step common to both regimes. No
measurability of the underlying existential witnesses is required. -/
lemma finite_sum {Ω X : Type} [Fintype Ω] [MeasurableSpace X] {ρ : Measure X}
    {b : Ω → X → ℝ≥0∞} {a₀ price : ℝ≥0∞} {J : Ω → ℝ≥0∞}
    (m : ∀ i, Measurable (b i))
    (v : ∀ i, (∫⁻ x, b i x ∂ρ) ≤ price * J i) :
    Measurable (fun x => a₀ * ∑ i, b i x) ∧
    (∫⁻ x, a₀ * ∑ i, b i x ∂ρ) ≤
      a₀ * (Fintype.card Ω : ℝ≥0∞) * price * ⨆ i, J i := by
  have s : Measurable (fun x => ∑ i, b i x) := Finset.measurable_sum _ fun i _ => m i
  refine ⟨measurable_const.mul s,?_⟩
  rw [lintegral_const_mul _ s,lintegral_finsetSum _ (fun i _ => m i),
    mul_assoc,mul_assoc,←nsmul_eq_mul,←Finset.card_univ,←Finset.sum_const]
  exact mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ =>
    (v i).trans (mul_le_mul' le_rfl (le_iSup J i)))

/-- The tree law is fixed before varying the two omitted chords
or their scales. Its restored slots have the enlarged bridge scales. -/
structure Block (p₀ : Seat r) (H : ℝ) (ρ : Core r.q r.J → RoughPin → ℝ≥0∞)
    (cal : Calibration F.base) (A : Graph.Settings) (D d M R ℓ : ℝ) where
  c : Pick r
  b : Deck (graph p₀ c) (Core r.q r.J) (TwoFee.gate F w H)
  K : Set (Joint r.J.verts)
  slice : Slice b cal A D d M R ℓ K
  law : b.ρ F w A n = ρ

namespace Block
variable {ρ : Core r.q r.J → RoughPin → ℝ≥0∞} (s : Block p₀ H ρ cal A D d M R ℓ)
def f := bill s.b A s.K
def J := lowIntegral (graph p₀ s.c) (test s.b s.K)

lemma measurable : Measurable s.f := s.slice.borel
lemma volume : integrate (pinLaw ρ) s.f ≤
    cost F w A n (Fintype.card (Core r.q r.J)) μ₀ * s.J := by
  have g := s.slice.volume
  rw [s.law] at g
  exact g

end Block

end
end CoulombR12.TwoLower
