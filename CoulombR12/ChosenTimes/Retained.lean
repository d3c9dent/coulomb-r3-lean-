import CoulombR12.ChosenTimes.Reading

/-! Physical mass on unstamped graphs and the simultaneous constraints on new times. -/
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

/-- One independent request per unstamped graph. The coefficient 40
is absolute and no factor from the old stamp penalty remains. -/
def Retained (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) (d M ε c Z : ℝ)
    (I : Full n) (a₀ s₀ : ℕ → ℝ) :=
  let Y := Pins.underlying (pool r B u ε c Z P.t₁ hn f I s₀)
  (∀ H ∈ Y, selected r B u ε c Z P.t₁ hn f H ∧ ∃ i ≤ r.g, Gap B u r f H i) ∧
  ∀ (k b : ℕ) (J : Full n → Pins.Request n),
    (∀ H ∈ Y, Valid B u r f H b (J H)) →
    let E := fun H => admitted B u r f H k b d M Z (J H) hn
    (∀ H ∈ Y, MeasurableSet (E H) ∧
      (∀ e, (draws B u r f M (J H) e).real univ = sums B u f P.t₁ e) ∧
      (∀ τ ∈ E H, Requirements B u r f H (J H) k b d M Z hn τ)) ∧
    target r B u c Z P.t₁ hn f I a₀ / 2 ≤
      ∑ H ∈ Y, 40^H.edgeSet.ncard * Pins.outerWeight (flags B u.ψ f) a₀ ((n:ℝ)^u.ζ)
        (sums B u f P.t₁) H * (Pins.timeProduct (draws B u r f M (J H)) H).real (E H)

theorem retain (s : Ready D u r.p Λ d M P)
    (times : GoodTimes B u r f hn I a₀ s₀ d M ε c Z (target r B u c Z P.t₁ hn f I a₀)) :
    Retained B u r hn f d M ε c Z I a₀ s₀ := by
  refine ⟨times.1,?_⟩
  intro k b J v E
  obtain ⟨m,cost⟩ := times.2 k b J v
  refine ⟨fun H a => ⟨m H a,?_,fun _ z => require s (v H a) z⟩,cost⟩
  intro e
  unfold draws sums
  rw [Function.comp_apply,measureReal_def,←fresh_total s.toSchedule (f e) r (J H).slot]
  exact s.setup.actual B u (f e) ⟨s.date.le,le_rfl⟩

end
end CoulombR12.ChosenTimes
