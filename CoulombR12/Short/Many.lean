import CoulombR12.Short.Integrate

/-! Multiple tested chords on one labelled realization class. Both choices of retained forces are tested on the original event. The absolute root phase is integrated only after the discrete choice. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Short
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]
open Comparison
variable {q : Sym2 V} {J : SimpleGraph V}
    (plan : Uniform F S A r₁ u₀ c d D m C L R M K r₀ n)
variable {paths : List (Sym2 V)} {Q : Finset (Sym2 V)} {r₂ : ℕ}
    {tag : Sym2 V → Bool} {flag : Bool}
    (f : b.B = Window.canonical F.toDensity)
    (mass : ∀ i, ν i univ ≤ ENNReal.ofReal K)
variable {V₀ : Set PhasePoint} {G₀ : SimpleGraph V} {v₀ : PhasePoint} {M₀ : ℕ}
variable {anchor : (V → RoughPin) → Icc (-a) T}
    {Z₀ : Set ((V → RoughPin) × PhasePoint)}

include plan f mass in
theorem many (pay : Long.{u} F V₀ C L R M K r₀ n) (mb : MeasurableSet V₀)
    (P : SimpleGraph V) (hr : 0 < r₂) (fan : FanPathBound P M₀)
    (hc : ∀ e ∈ Q, IsPresentChord b.G b.tree P e)
    (size : packK (2*r₂) M₀ ≤ Q.card) (tag : Sym2 V → Bool)
    (me : MeasurableSet Z₀)
    (w : ∀ mode : Option Bool, ∃ (U : Frame.Pulses b C n) (anchor : (V → RoughPin) → Icc (-a) T),
      Measurable anchor ∧ (∀ p z, (p,z) ∈ Z₀ → toZero U anchor p z ∈ V₀) ∧
      ∀ z ∈ V₀, Admits F S r₁ u₀ c d D m (lift U z) Q L R M r₀ ν μ
        (fiber U anchor Z₀ z) V₀ tag mode) :
    ((Measure.pi ν).prod volume) Z₀ ≤ volume V₀ * cost K n (Fintype.card V) r₂ := by
  obtain ⟨mode,h⟩ := decision plan f pay P hr fan hc size tag
  obtain ⟨U,anchor,a,r,p⟩ := w mode
  exact integrate a me mb r (fun z hz g =>
    h z (lift U z) ν μ mass _ g (p z hz))

end
end CoulombR12.Short
