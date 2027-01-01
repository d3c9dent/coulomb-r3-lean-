import CoulombR12.TwoUpper.Region

/-! The pin integral is independent of the chosen finite enumeration of the non-heavy slots. -/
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

/-- Transport the change of variables across the two presentations of
the complement of one slot. The enumeration does not affect the result. -/
lemma rest_eq {i : I} [ι : Fintype (Others i)] {ν : I → Measure RoughPin}
    {d₀ : Others i → Measure RoughPin} (l : ∀ j : Others i, ν j.val = d₀ j) :
    Anchor.rest ν i = Measure.pi d₀ := by
  have e : ι = Subtype.fintype (fun j => ¬j = i) := Subsingleton.elim ..
  subst ι
  unfold Anchor.rest
  rw [funext l]

lemma left_volume {V : Type} [Fintype V] [DecidableEq V] {D₀ G : SimpleGraph V}
    (f : Frame D₀ I) [ι : Fintype (Others f.slot)]
    (s : Slots G (Others f.slot ⊕ Fin 2)) {ρ : Others f.slot → RoughPin → ℝ≥0∞}
    {X : ℝ → Anchor.Pair} {a₀ : Integrand V} (m : Continuous X) (j : RoughPin)
    (p : ∀ i, Measurable (ρ i)) (q : ∀ i y, ρ i y ≠ ⊤)
    (r₀ : Measurable (uncurry a₀)) (α : ℝ≥0∞) (F : FlowData a σ) :
    (∫⁻ v, Paper.excess (deposit ρ v) (α * s.pair a₀
      (f.plant (Monitor.clock F) F.field X (merge f.slot j v)) (clocks v))
      ∂Measure.pi (pinLaw ρ)) ≤
    α * ShortRank.Model.mass (TwoIntegral.rest f.left f.right)
      (fun z => ShortRank.Model.timeMass G.edgeFinset (a₀ z)) 0 := by
  have e : ι = Subtype.fintype (fun i => ¬i = f.slot) := Subsingleton.elim ..
  subst ι
  have eq : Paper.sites f = TwoIntegral.rest f.left f.right := by
    ext x
    rw [Paper.site_iff,Frame.free,TwoIntegral.mem_rest]
  have h := TwoSpread.leftCost f s (ShortTwo.preserves F) m j p q r₀ α
  rw [eq] at h
  exact h

end
end CoulombR12.TwoUpper
