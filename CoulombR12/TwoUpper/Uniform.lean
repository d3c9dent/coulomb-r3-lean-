import CoulombR12.TwoUpper.Local

/-! The supremum of the retained models obeys the uniform rank-two bound, with both speed regimes. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoUpper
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
variable {h₁ : History F w A n μ₁}
    {b₁ : Deck (CoreGraph.outside (graph (Seat.zero r) c) (TwoIntegral.rest g.left g.right))
      (Others g.slot) (TwoFee.gate F w H)}
    {j : RoughPin} {p₁ : Others g.slot → RoughPin} {x₀ x₁ : PhasePoint} {m₀ : ℝ}
    {clock : (Core r.q r.J → RoughPin) → ℝ} {y₁ : Config (Core r.q r.J)}
set_option synthInstance.maxSize 900
open TwoObserved (Fixed rad scene planted fixedJoint)
open TwoIntegral (highIntegral)
open TwoWeights (localFactor amount event)
variable {D : ℝ} {K : Set ((RoughPin × PhasePoint) × Joint r.J.verts)} {T : Set (Pins.Times n)} {m : ℕ}
    {u : RoughPin × PhasePoint} {E : Set (Config (Core r.q r.J) × PhasePoint)}

/-- Apply l:inthigh to every term of the supremum. Both the true heavy
pin time and the initialized comparison pair are allowed to vary. -/
theorem model_bound (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (cal : Calibration F.base) (sup : cal.Supply.{0} w.β) (hp : 1 ≤ H)
    (yn : 0 ≤ Y) (mp : 0 ≤ m₀) (fine : A.ψ ≤ μ₁) (wide : 2*w.p.lam ≤ μ₀) (m : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {U : Full n} {r : Route w U} {g : Mount r}
        {ν : Core r.q r.J → Measure RoughPin} {Ω : Type} [Fintype Ω] {D d M Q : ℝ}
        (s : Ω → Block g H ν cal A D d m₀ Y M Q),
      0 < Q → Q ≤ 2 → Fintype.card r.J.verts ≤ m →
      (⨆ i, (s i).J) ≤ C * ENNReal.ofReal
        (TwoIntegral.DM n M / (Residence.thin μ₁ n * Q)^2) := by
  obtain ⟨C,c,q⟩ := TwoCover.small_inthigh F w A cal sup
    (gate_one F w (zero_le_one.trans hp)) m
  refine ⟨C,c,?_⟩
  filter_upwards [q,TwoObserved.range w F cal A yn mp fine wide m] with n b a₀
  intro U r g ν Ω _ D d M Q s qp qu card
  apply iSup_le
  intro i
  unfold Block.J total
  apply iSup_le
  intro u
  exact b (TwoLayout.twice (Seat.zero r) (s i).c) (TwoLayout.adj g (s i).c) card
    ((s i).slice.measurable u) ((s i).slice.small u) qp qu
    ((s i).slice.admitted a₀ card hp u)

end
end CoulombR12.TwoUpper
