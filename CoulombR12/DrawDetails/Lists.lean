import CoulombR12.DrawDetails.Admissible

/-! Old witnessing stamps are chosen before requests and draws. The new stamp cap, path bound and common recent window hold throughout the same admissible set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.DrawDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2 ChosenTimes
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

def Simultaneous (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) (d M ε c Z : ℝ)
    (I : Full n) (a₀ s₀ : ℕ → ℝ) :=
  let Y := Pins.underlying (pool r B u ε c Z P.t₁ hn f I s₀)
  (∀ H ∈ Y, (∃ X, pool r B u ε c Z P.t₁ hn f I s₀ X ∧ X.1.sub = H) ∧
    selected r B u ε c Z P.t₁ hn f H ∧ ∃ i ≤ r.g, Gap B u r f H i) ∧
  ∀ (k b : ℕ) (J : Full n → Pins.Request n),
    (∀ H ∈ Y, Valid B u r f H b (J H)) →
    let E := fun H => admitted B u r f H k b d M Z (J H) hn
    (∀ H ∈ Y, MeasurableSet (E H) ∧
      (∀ e, (draws B u r f M (J H) e).real univ = sums B u f P.t₁ e) ∧
      (∀ τ ∈ E H,
        let U := Pins.restamp H (Pins.bins (Fin n) B.T (by exact_mod_cast hn : 3 ≤ (n:ℝ))) τ
        Requirements B u r f H (J H) k b d M Z hn τ ∧
        stampVariation U ≤ cap r k b Z ∧
        Pins.Tracks H B.T τ (C₁₀ r k b Z) ∧
        ∀ e ∈ H.edgeSet, ¬Isolated B (f e) u.ε →
          P.N^(-r.p.a/2) < ((f e).dStar u.Tbar).real univ →
          Nearby B u d (f e) ∧ τ e ∈ neighbourhood B u (f e))) ∧
    target r B u c Z P.t₁ hn f I a₀ / 2 ≤
      ∑ H ∈ Y, 40^H.edgeSet.ncard * Pins.outerWeight (flags B u.ψ f) a₀ ((n:ℝ)^u.ζ)
        (sums B u f P.t₁) H * (Pins.timeProduct (draws B u r f M (J H)) H).real (E H)

theorem combined (s : Dates.Schedule D u r.p d M P)
    (x : Retained B u r hn f d M ε c Z I a₀ s₀) :
    Simultaneous B u r hn f d M ε c Z I a₀ s₀ := by
  refine ⟨fun H h => ⟨(Pins.underlying_iff _ _).mp h, x.1 H h⟩, ?_⟩
  intro k b J valid E
  obtain ⟨lists,lower⟩ := x.2 k b J valid
  refine ⟨?_,lower⟩
  intro H hH
  obtain ⟨me,wt,good⟩ := lists H hH
  refine ⟨me,wt,?_⟩
  intro τ ht U
  have r₀ := good τ ht
  refine ⟨r₀,r₀.variation,r₀.tracks,?_⟩
  intro i hi off big
  exact ⟨s.close _ ⟨off,big⟩,(nearby_time s r₀ hi off big).2.2.2⟩

end
end CoulombR12.DrawDetails
