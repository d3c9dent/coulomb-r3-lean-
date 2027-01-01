import CoulombR12.Inflate.History

/-! A single measurable majorant for the supremum of all admissible products. No independent lists of shells. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InflatedSections
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 SimpleGraph
open Returns Probe
open Exceptional hiding high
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
  {V : Type} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}
open Rays ForceTree Inflate
variable {M₁ M ρ X : ℝ} {J : SimpleGraph V} {mat : Rays.Matching J}
    {pred : V → V} {I : Finset V} {ν : V → Measure RoughPin}
set_option maxRecDepth 4096

theorem interpolation {x y : ℝ≥0∞} (lo : 1 ≤ ρ) (hi : ρ ≤ 5/4)
    (h : x^(5/4 : ℝ) ≤ y ∧ x ≤ y) : x^ρ ≤ y := by
  rcases le_total 1 x with a|a
  · exact (ENNReal.rpow_le_rpow_of_exponent_le a hi).trans h.1
  exact (ENNReal.rpow_le_rpow_of_exponent_ge a lo).trans (by simpa using h.2)

/-- No selection of the history is made. Take the supremum over all
admissible systems, labels, starting data and stopping endpoints that
realize the specified pins and the changed edges. -/
def value (F : FlowData a T) (w : Coordinates.Range) (u : Graph.Settings)
    (Λ : Finset ℝ) (C M₁ M K L : ℝ) (n : ℕ) (b : Frame V a T)
    (mat : Rays.Matching J) (pred : V → V) (I : Finset V) (ρ : ℝ)
    (p : V → RoughPin) : ℝ≥0∞ :=
  sSup {y : ℝ≥0∞ | ∃ (B : GroupSystem n) (hn : 3 ≤ n) (hc : B.cls = fun _ => 0)
      (σ : V → Fin n) (x : Free n) (W : Weights) (S : Threshold W (Initial.law F.extended))
      (c d D : ℝ) (m : ℕ),
    History F S w u Λ c d D m M₁ M K L Primitive.full b J σ p hn hc x ∧
    Root B (pulses b C n J mat) σ p ∧
    (∀ i ∈ I, Graph.enlarged F.base u (labels hn hc s(σ i,σ (pred i))) B.t₁) ∧
    ratioTree F.base u σ pred I hn hc ^ ρ = y}

theorem control (lim : Limits F A r₁ u₀ Λ C M₁ M K L n)
    (field : b.B = Window.canonical F.toDensity)
    (zp : 0 < u₀.ζ) (low : 0 ≤ min u₀.κ (10*u₀.a)) (len : F.base.T = T)
    (edge : ∀ i ∈ I, b.edge (pred i) i) (lo : 1 ≤ ρ) (hi : ρ ≤ 5/4)
    (p : V → RoughPin) :
    value F r₁ u₀ Λ C M₁ M K L n b mat pred I ρ p ≤
      upper (pulses b C n J mat) pred I u₀.ζ p := by
  apply sSup_le
  rintro y ⟨P,hn,hc,σ,x,W,S,c,d,D,m,h,root,ch,rfl⟩
  have e := Inflate.from_history lim field h root ch
  exact interpolation lo hi (Inflate.upper_bound e edge len zp low)

end
end CoulombR12.InflatedSections
