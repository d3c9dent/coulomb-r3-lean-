import CoulombR12.PinVolume.Single

/-! The many-chord bound in the original product measure at a fixed root phase. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PinVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
open scoped Interval RealInnerProductSpace
open Short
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
    (plan : Short.Uniform F S A r₁ u₀ c d D m C L R M K r₀ n)
variable {paths : List (Sym2 V)} {Q : Finset (Sym2 V)} {r₂ : ℕ}
    {tag : Sym2 V → Bool} {flag : Bool}
    (f : b.B = Window.canonical F.toDensity)
    (mass : ∀ i, ν i univ ≤ ENNReal.ofReal K)
variable {V₀ : Set PhasePoint} {G₀ : SimpleGraph V} {v₀ : PhasePoint} {M₀ : ℕ}

set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

include f mass in
/-- All tested chords are integrated at once with the same fixed root phase.
The short-chord assumption consists of the actual admitting histories. -/
theorem many (h : Estimates.{u} F S A r₁ u₀ c d D m C L R M K r₀ V₀ n)
    (G : SimpleGraph V) (hr : 0 < r₂) (fan : FanPathBound G M₀)
    (hc : ∀ e ∈ Q, IsPresentChord b.G b.tree G e)
    (sizeQ : packK (2*r₂) M₀ ≤ Q.card)
    (z : PhasePoint) (U : Frame.Pulses (based b z) C n) (me : MeasurableSet E)
    (dom : ∀ i, DensityBound U R M r₀ ν μ i)
    (supp : ∀ p ∈ E, ∀ i, Support U V₀ R p i)
    (dyn : ∀ p ∈ E, Dynamics U Q p L)
    (short : ∀ e ∈ Q, chordCycleLen b.G e ≤ 300 →
      Covers F S r₁ u₀ c d D m U e L R M r₀ ν μ E) :
    Measure.pi ν E ≤ upper K n b.G.edgeFinset.card r₂ := by
  have p : 0 < packK (2*r₂) M₀ := by unfold packK; omega
  obtain ⟨e,l⟩ := Finset.card_pos.mp (p.trans_le sizeQ)
  obtain ⟨v,y,_,ne,_⟩ := hc e l
  obtain ⟨mode,pay⟩ := Short.decision (b:=b) h.paths f h.several G hr fan hc sizeQ
    (fun _ => true)
  refine (pay z U ν μ mass E me ?_).trans
    (many_le h.paths.free.cap h.paths.free.large (size b ne).1 r₂)
  cases mode with
  | none => exact ⟨dom,supp,dyn⟩
  | some flag => exact fun e l c _ => short e l c

end
end CoulombR12.PinVolume
