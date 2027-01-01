import CoulombR12.TwoUpper.Center

/-! Uniform Q squared payment for the fixed tree laws and all mass bins. -/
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

/-- The order of quantifiers distinguishes the fixed time-band
parameter m₀ from the mass exponent M and the initial speed band Q,
which may both vary with n. -/
def Volumes (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (cal : Calibration F.base) (m₀ Y : ℝ) (m n : ℕ) (C : ℝ≥0∞) :=
  ∀ {U : Full n} {r : Route w U} {g : Mount r}
    {ν : Core r.q r.J → Measure RoughPin} {H D d M Q : ℝ}
    (s : Block g H ν cal A D d m₀ Y M Q),
    1 ≤ H → 0 ≤ D → D ≤ 1/18 → 0 < Q → Fintype.card r.J.verts ≤ m →
    AnchorVolume.Majorant ν s.E (rad n) s.fee (prefactor F w A g C Q * s.J)

theorem volumes (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (cal : Calibration F.base) (sup : cal.Supply.{0} w.β)
    (bar : A.Tbar = a) (yn : 0 ≤ Y) (mp : 0 ≤ m₀)
    (fine : A.ψ ≤ μ₁) (wide : 2*w.p.lam ≤ μ₀) (m : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n in atTop, Volumes F w A cal m₀ Y m n C := by
  obtain ⟨C,c,q⟩ := AnchorVolume.ordinary (B:=F.extended) w cal A bar mp yn fine wide m
  refine ⟨C,c,?_⟩
  filter_upwards [ready F w A cal sup,q] with n b u
  intro U r g ν H D d M Q s hp dn du qp card
  have : ∀ i, IsFiniteMeasure (ν i) :=
    s.law.finite b (zero_le_one.trans hp) dn du
  unfold prefactor
  rw [mul_assoc _ (price F w A g)]
  exact u g.toFrame card F.field (MeasuredChord.original F) Q qp r.q g.slot.val dn du ν
    s.law.heavy s.clock s.E s.compact (fun y x l => (s.retained y x l).witness)
    _ s.slice.charge_m _ (s.slice.sections s.law s.E)

end
end CoulombR12.TwoUpper
