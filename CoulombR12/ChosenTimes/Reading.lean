import CoulombR12.WordBounds.Prepare
import CoulombR12.Dates.Reading
import CoulombR12.Dates.Theorem

/-! Simultaneous admissibility and pointwise scales on each accepted list of times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ChosenTimes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 SimpleGraph
open Passages Angles Individual Graph Extraction Dates Sync
open FirstEquality (Gaps)
variable {n k b q : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P : GroupSystem n} {u : Settings} {r : Coordinates.Range}
    {Λ : Finset ℝ} {d M Z c C ε W : ℝ} {e : Sym2 (Fin n)}
    {hn : 3 ≤ n} {H I : Full n} {f : Sym2 (Fin n) → LocalEdge P}
    {a₀ s₀ : ℕ → ℝ} {J : Pins.Request n} {τ : Pins.Times n}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

/-- The assertions concern the new draws, with no extension inequality on
their stamps. For a prescribed synchronized edge the target itself is used,
including when the designated outer interval replaces the middle interval. -/
structure Requirements (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (f : Sym2 (Fin n) → LocalEdge P) (H : Full n) (J : Pins.Request n) (k b : ℕ)
    (d M Z : ℝ) (hn : 3 ≤ n) (τ : Pins.Times n) : Prop where
  variation : stampVariation (Pins.restamp H (Pins.bins (Fin n) B.T
    (by exact_mod_cast hn : 3 ≤ (n:ℝ))) τ) ≤ Pins.variationCap Z (Pins.shifts r.g k b)
  tracks : Pins.Tracks H B.T τ (4+Pins.variationCap Z (Pins.shifts r.g k b)+200)
  blockTime : ∀ e ∈ H.edgeSet, block B u r J.slot (f e) → τ e = 0
  physical : ∀ e ∈ H.edgeSet, ¬block B u r J.slot (f e) → Reading B u r (f e) J d M (τ e)
  prescribed : ∀ e ∈ H.edgeSet, e ∈ J.prescribed → τ e ∈ J.target e
  synced : ∀ e ∈ H.edgeSet, ¬Marks.marked B u.ψ (f e) → governed B u r.p f H k J e →
    (e ∈ J.prescribed → J.target e ⊆ Dates.middle B u (f e)) → τ e ∈ Dates.middle B u (f e)

theorem require (x : Ready D u r.p Λ d M P) (req : Valid B u r f H b J)
    (draw : τ ∈ admitted B u r f H k b d M Z J hn) :
    Requirements B u r f H J k b d M Z hn τ :=
  ⟨draw.2.1,draw.2.2,fun _ he => anchor draw he,fun _ he => reading x draw he,
    fun _ he => target_time req draw he,fun _ he => interquartile draw he⟩

theorem pointscale (x : Requirements B u r f H J k b d M Z hn τ)
    (he : e ∈ H.edgeSet) (off : ¬ block B u r J.slot (f e)) :
    Pins.scaleAt (f e) (τ e) ≤ P.N^(-1/2+d) * (Dates.mass B u (f e))^(-1/2:ℝ) :=
  (x.physical e he off).point

end
end CoulombR12.ChosenTimes
