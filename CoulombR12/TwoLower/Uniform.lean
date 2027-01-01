import CoulombR12.TwoLower.Local

/-! All the models actually used obey the small-span estimate of l:intlow. -/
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

/-- The supremum here is over the actual compact models of the
retained choices. Its bound is uniform in the tree, not just in the
chord times. -/
theorem model_bound (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (cal : Calibration F.base) (supply : cal.Supply.{0} w.β)
    (hp : 0 ≤ H) (rp : 0 ≤ R) (k : ℕ) (gp : 0 < (w.g:ℝ)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {U : Full n} {r : Route w U} {p₀ : Seat r}
        {ρ : Core r.q r.J → RoughPin → ℝ≥0∞} {Ω : Type} [Fintype Ω]
        {D d M ε : ℝ} (s : Ω → Block p₀ H ρ cal A D d M R (TwoIntegral.delay n (3*w.g) ε)),
      Fintype.card r.J.verts ≤ k →
      (⨆ i, (s i).J) ≤ C * ENNReal.ofReal
        ((Residence.thin μ₀ n)⁻¹ * (n:ℝ)^(1/3+μ₀+2*ε)) := by
  obtain ⟨C,c,q⟩ := TwoCover.small_intlow F w A cal supply (gate_one _ _ hp)
    (show 0 < 3*(w.g:ℝ) by positivity) rp k
  refine ⟨C,c,?_⟩
  filter_upwards [q] with n m
  intro U r p₀ ρ Ω _ D d M ε s card
  apply iSup_le
  intro i
  obtain ⟨x,l,cl,e⟩ := (s i).slice.admitted hp
  exact m (TwoLayout.twice p₀ (s i).c) cl card
    (s i).slice.measurable (s i).slice.small e

end
end CoulombR12.TwoLower
