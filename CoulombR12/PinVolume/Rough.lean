import CoulombR12.PinVolume.Many

/-! Quantification over tree sizes, probability measures, tested chords, free variables and root phases. -/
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

/-- The frame supplies the rooted tree and the history-independent phase at
zero. Pins attached to non-root vertices correspond to the tree edges. -/
structure Conclusions (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (c d D : ℝ) (m : ℕ)
    (C L R M K r₀ : ℝ) (V₀ : Set PhasePoint) (n : ℕ) : Prop where
  one : ∀ {V : Type u} [Fintype V] [DecidableEq V] (b : Frame V a T)
    (U : Frame.Pulses b C n) (v y : V) (z : PhasePoint)
    (ν : V → Measure RoughPin) [∀ i, IsFiniteMeasure (ν i)]
    (μ : V → Measure R3) [∀ i, IsProbabilityMeasure (μ i)] (E : Set (V → RoughPin)),
    b.B = Window.canonical F.toDensity → b.α = (fun _ => z) → v ≠ y → ¬ b.G.Adj v y →
    MeasurableSet E → (∀ i, ν i univ ≤ ENNReal.ofReal K) →
    (∀ i, DensityBound U R M r₀ ν μ i) →
    (∀ p ∈ E, ∀ i, Support U V₀ R p i) → (∀ p ∈ E, Dynamics U {s(v,y)} p L) →
    (b.G.dist v y < 8 → Charged F S r₁ u₀ c d D m U v y L R M r₀ ν μ E) →
    Measure.pi ν E ≤ upper K n b.G.edgeFinset.card 1
  subtree : ∀ {V : Type u} [Fintype V] [DecidableEq V] (b : Frame V a T)
    (U : Frame.Pulses b C n) (v y : V) (z : PhasePoint)
    (ν : V → Measure RoughPin) [∀ i, IsFiniteMeasure (ν i)]
    (μ : V → Measure R3) [∀ i, IsProbabilityMeasure (μ i)] (E : Set (V → RoughPin)),
    b.B = Window.canonical F.toDensity → b.α = (fun _ => z) → v ≠ y → ¬ b.G.Adj v y →
    MeasurableSet E → (∀ i, ν i univ ≤ ENNReal.ofReal K) →
    ∀ (active : V → Prop) [DecidablePred active] (z₀ : {i // ¬active i} → RoughPin),
    (∀ i, ¬active i → ∀ j ∈ (treePath b.G b.tree b.root i).support, ¬active j) →
    (8 ≤ Integrals.count b v y active ∨ ∀ i, b.free s(v,y) i → active i) →
    (∀ i, active i → DensityBound U R M r₀ ν μ i) →
    (∀ p ∈ E, ∀ i, active i → Support U V₀ R p i) → (∀ p ∈ E, Dynamics U {s(v,y)} p L) →
    (b.G.dist v y < 8 → Charged F S r₁ u₀ c d D m U v y L R M r₀ ν μ E) →
    Measure.pi (fun i : Subtype active => ν i.val) (roughPinSection active z₀ E) ≤
      upper K n b.G.edgeFinset.card 1
  packed : ∀ {V : Type u} [Fintype V] [DecidableEq V] (b : Frame V a T) (z : PhasePoint)
    (U : Frame.Pulses (based b z) C n)
    (ν : V → Measure RoughPin) [∀ i, IsFiniteMeasure (ν i)]
    (μ : V → Measure R3) [∀ i, IsProbabilityMeasure (μ i)] (E : Set (V → RoughPin)),
    b.B = Window.canonical F.toDensity → MeasurableSet E → (∀ i, ν i univ ≤ ENNReal.ofReal K) →
    ∀ (G : SimpleGraph V) {r M₀ : ℕ}, 0 < r → FanPathBound G M₀ →
    ∀ Q : Finset (Sym2 V), (∀ e ∈ Q, IsPresentChord b.G b.tree G e) →
    packK (2*r) M₀ ≤ Q.card →
    (∀ i, DensityBound U R M r₀ ν μ i) →
    (∀ p ∈ E, ∀ i, Support U V₀ R p i) → (∀ p ∈ E, Dynamics U Q p L) →
    (∀ e ∈ Q, chordCycleLen b.G e ≤ 300 →
      Covers F S r₁ u₀ c d D m U e L R M r₀ ν μ E) →
    Measure.pi ν E ≤ upper K n b.G.edgeFinset.card r

/-- Proposition p:rough for fixed roots with the original admitting history
restrictions in the short case. No section estimate is taken as a premise. -/
theorem proposition_rough (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings) :
    ∃ (D : ℝ) (m : ℕ), 0 < D ∧ Represents F (bulkKStar r₁.β) D m ∧
      ∀ c d : ℝ, 0 < c → d ≤ Local.localTime F.M →
      (∀ n, (monitor F S c d D m n).Valid) ∧
      ∀ C L R M K r₀ : ℝ, 1 ≤ C → F.M*T ≤ L → 0 < R → 1 ≤ M → 1 ≤ K → 0 ≤ r₀ →
      ∀ V₀ : Set PhasePoint, MeasurableSet V₀ → (volume : Measure PhasePoint) V₀ < ⊤ →
      ∀ᶠ n : ℕ in atTop, Conclusions.{u} F S r₁ u₀ c d D m C L R M K r₀ V₀ n := by
  obtain ⟨A,D,m,_,p,u,w⟩ := thresholds.{u} F S r₁ u₀
  refine ⟨D,m,p,u,?_⟩
  intro c d cp dl
  obtain ⟨l,v⟩ := w c d cp dl
  refine ⟨l,?_⟩
  intro C L R M K r₀ hc hL hR hM hK hr V₀ q e
  filter_upwards [v C L R M K r₀ hc hL hR hM hK hr V₀ q e] with n h
  constructor
  · intro V _ _ b U v y z ν _ μ _ E f r ne no me mass
    exact single (U:=U) (μ:=μ) f mass h r ne no me
  · intro V _ _ b U v y z ν _ μ _ E f r ne no me mass active _ z₀
    exact fixed (U:=U) (μ:=μ) f mass h r ne no me active z₀
  · intro V _ _ b z U ν _ μ _ E f me mass G r M₀ hr fan Q l t
    exact many (μ:=μ) f mass h G hr fan l t z U me

end
end CoulombR12.PinVolume
