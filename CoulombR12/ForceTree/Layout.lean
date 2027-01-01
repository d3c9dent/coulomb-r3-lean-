import CoulombR12.ForceTree.Partner

/-! The comparison forest must cover every physical partner, including one whose label lies outside the displayed path. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ForceTree
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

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
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]
open Comparison
open CoulombR3.Section3.TreeVolume
variable {J : SimpleGraph V} {q : Sym2 V} {f : RoughPin} {V₀ : Set PhasePoint}
    {r₂ : ℕ} {v₀ : PhasePoint}
variable {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
    (facts : Facts A r₁ u₀ B) (strong : strongPin B T u₀ e)
open Rays Primitive
variable {ρ τ : ℝ}
variable {l : Level} {g : ℝ → R3}
variable {k : Fin n} (delta : r₁.δ' ≤ r₁.p.deltaStar) (term : Graph.Terminal r₁ D₀ Z n)
    (inj : Injective σ)

structure Layout (l : Level) (B : GroupSystem n) (u₀ : Graph.Settings) (b : Frame V a T)
    (J : SimpleGraph V) (σ : V → Fin n) : Prop where
  inj : Injective σ
  fit : J ≤ b.G
  kept : ∀ {v y}, J.Adj v y → high l B T u₀ (σ v) (σ y)
  all : ∀ v i, σ v ≠ i → high l B T u₀ (σ v) i → ∃ y, J.Adj v y ∧ σ y = i

def Measured (b : Frame V a T) (J : SimpleGraph V) (hn : 3 ≤ n)
    (hc : B.cls = fun _ => 0) (σ : V → Fin n) (p : V → RoughPin) (M : ℝ) :=
  ∀ v y, b.edge v y → J.Adj v y →
    p y = Kick.token B (σ y) (σ v) (p y).1 ∧
    central (labels hn hc s(σ v,σ y)) M (p y).1

variable (lay : Layout l B u₀ b J σ)

include lay in
lemma Layout.complete (j : Matching J) (z : J.Adj v y) :
    ∀ k, σ v ≠ k → k ≠ σ y → ¬high l B T u₀ (σ v) k := by
  intro k e ne m
  obtain ⟨o,f,rfl⟩ := lay.all v k e m
  exact ne (congrArg σ (j f z))

include h delta term lay in
theorem Layout.matching : Matching J := by
  intro v y z p q
  exact lay.inj (partner h delta term (lay.inj.ne p.ne) (lay.inj.ne q.ne)
    (lay.kept p) (lay.kept q))

include lay in
theorem Layout.trace (inj₂ : IsPresentChord b.G b.tree
      ((Fan.graph F u₀ B x.val).comap σ) q) (u : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x) :
    Incidence.Trace F u₀ hn hc x b J σ q := by
  refine ⟨lay.inj,inj₂,fun _ a => lay.fit a,?_⟩
  intro v y _ e
  have f := hard u (lay.inj.ne e.ne) (lay.kept e)
  rw [strongPin,u.setup.size] at f
  exact f

end
end CoulombR12.ForceTree
