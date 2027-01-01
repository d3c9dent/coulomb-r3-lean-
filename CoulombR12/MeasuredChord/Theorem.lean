import CoulombR12.MeasuredChord.Sections

/-! Single-chord estimate, with the power and order of quantifiers in R12. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MeasuredChord
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open VelocityTest (code)
open ChordFlight (mem idx_ne distinct Quiet Same Near)
open ChordData (signed)
open IntervalVolume (Plain)
open AnchorMeasure (allows)
open Returns (Weights Threshold)
open Spread (loose)
variable {h : Anchor.Mount a₀} {x₀ y₀ z₀ : a₀.J.verts}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {J₀ m : ℕ} {c d₁ D₁ : ℝ} {chk : Comparison.Check F S c d₁ D₁ 0 n}
    {B : (Ed a₀.q → RoughPin) → Prop} {g g' : Ed a₀.q → RoughPin}
    (off : Plain a₀ h.slot.val) (sz : (internal a₀).card ≤ J₀)
    (pn : FineGate.Sizes F w Z χ k b J₀ n)
open Specification (twig)
open ChordFlight (spoke spoke_adj)
open SelectedPins (pin cost)

open OneChord (join spine others onTree Path)
open AnchorVolume (admits restricted Sections)
open TreeVolume (Config)
open AnchorFlight (Board Setup Peak date motion fee estimate measured board paper_sizes)
open Restoration (R Rp)
open CoulombR12.Tree (μ₀ μ₁)
variable {N Q₀ M₁ Y K : ℝ} {J : ℝ≥0∞}
    {E : Set (Config (spine a₀) × PhasePoint)} {q : RoughPin}
    {u v₀ : spine a₀ → RoughPin} {z' z'' : PhasePoint}
    {U : RoughSpatialField} {m₁ : ℕ}
    {clock : (spine a₀ → RoughPin) → ℝ}
    (mp : 0 ≤ M₁) (wide : 2*w.p.lam ≤ μ₀)
    (bd : Board w (B:=F.extended) cal A.A Z M₁ μ₁ (A.ψ/1000) μ₀ n m₁)
    (card : Fintype.card a₀.J.verts ≤ m₁)
    (fld : TreeVolume.Kick.FieldOnInterval F.extended U)

/-- Lemma l:onechord for either of the two ways of holding fixed the
absolute pair at zero. This covers the marked block and single cases and
the low weight comparison. The omitted slot may carry a nonordinary law. -/
theorem lemma_onechord_fixed (F : FlowData a σ) (w : Coordinates.Range)
    (cal : Calibration F.base) (A : Graph.Settings) (J₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {X : Set (State n)} {Z d M ε v η D c d₁ D₁ β : ℝ} {k b m : ℕ}
      {Λ : Finset ℝ} {J₁ : Set PhasePoint} {W : Weights}
      {S : Threshold W (Initial.law F.extended)}
      {obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X}
      {χ : ℝ}, ChordSection.Info obs cal d M ε v η χ k b J₀ J₁ →
      ∀ {H : Full n} {a₀ : Specification.Route w H},
      (graphOf a₀).edgeSet.ncard ≤ J₀ →
      ∀ (h : Anchor.Mount a₀), Plain a₀ h.slot.val →
      ∀ x y, loose a₀ (x,y) → ∀ L : Volume.Shell a₀.q,
      ∀ (p p' : PhasePoint) (q : RoughPin) (U : Set (spine a₀ → RoughPin)),
        MeasurableSet U →
        (∀ g, join h q g ∈ U → ∃ P, OneChord.Admit obs cal d M ε v η χ k b J₁
          h x y L p p' q g P) →
        (∫⁻ v', U.indicator (fun _ => 1) (Anchor.merge h.slot q v')
          ∂Anchor.rest (onTree a₀ (laws w cal A v L a₀.F)) h.slot) ≤ power n (-Fan.η/1000) := by
  filter_upwards [OneChord.absorb F w A J₀] with n b₀
    X Z d M ε v η D c d₁ D₁ β k b m Λ J₁ W S obs χ info H a₀ size h plain x y chord L p p' q U mu live
  exact (OneChord.fixed_section plain (Seeds.size size) info chord mu live).trans b₀

/-- Lemma l:onechord in the unmarked anchor construction. The time and
relative reading are frozen in each section, the old root is projected
out, and the first absolute phase varies over the union of balls.
The same threshold works for all choices and all compact restrictions. -/
theorem lemma_onechord (F : FlowData a σ) (w : Coordinates.Range)
    (cal : Calibration F.base) (A : Graph.Settings) (J₀ : ℕ) (Z M₁ : ℝ)
    (zn : 0 ≤ Z) (mp : 0 ≤ M₁) (fine : A.ψ ≤ μ₁) (wide : 2*w.p.lam ≤ μ₀) :
    ∀ᶠ n : ℕ in atTop, ∀ {X : Set (State n)} {d M ε v η D c d₁ D₁ β : ℝ} {k b m : ℕ}
      {Λ : Finset ℝ} {J₁ : Set PhasePoint} {W : Weights}
      {S : Threshold W (Initial.law F.extended)}
      {obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X},
      ChordSection.Info obs cal d M ε v η μ₁ k b J₀ J₁ →
      ∀ {H : Full n} {a₀ : Specification.Route w H},
      (graphOf a₀).edgeSet.ncard ≤ J₀ →
      ∀ (h : Anchor.Mount a₀), Plain a₀ h.slot.val →
      ∀ x y, loose a₀ (x,y) → ∀ L : Volume.Shell a₀.q,
      ∀ (Q₀ K Y : ℝ) (E : Set (Config (spine a₀) × PhasePoint)), IsCompact E →
        (∀ t z, (t,z) ∈ E → Source obs cal d M ε v η k b J₁ h x y L M₁ Q₀ t z) →
        Sections h.slot (onTree a₀ (laws w cal A v L a₀.F)) E (R (2*μ₁) n) K Y
          (fun _ => 1) (power n (-Fan.η/1000)) := by
  filter_upwards [OneChord.absorb F w A J₀,twice (F:=F) cal M₁ (J₀+1),
    board (B:=F.extended) w cal M₁ (J₀+1) (paper_sizes A.pp fine) A.ap zn] with n b₀ t p
    X d M ε v η D c d₁ D₁ β k b m Λ J₁ W S obs info H a₀ size h plain x y chord L Q₀ K Y E mE live q q₀ z z₀
  exact (sections plain (Seeds.size size) mp wide p (Specification.Route.inside_size size)
    info t chord mE live q q₀ z z₀).trans b₀

end
end CoulombR12.MeasuredChord
