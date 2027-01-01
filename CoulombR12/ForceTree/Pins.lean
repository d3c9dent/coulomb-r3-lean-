import CoulombR12.ForceTree.Chord

/-! Obtain the velocity support from the two flights at the common measurement time. Verify the position and signed bridge tests directly from the physical edge. -/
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
variable {ε M₁ D₁ : ℝ} {Q : Finset (Sym2 V)} {z₀ : PhasePoint}
    {anchor : (V → RoughPin) → Icc (-a) T} {Z₀ : Set ((V → RoughPin) × PhasePoint)}
    {match₀ : Matching J}
variable {τ₀ d₂ R₁ H₀ : ℝ} {flag : Bool} {tag : Sym2 V → Bool}
    (lim : Limits F A r₁ u₀ Λ C M₁ M K L n)
    (field : b.B = Window.canonical F.toDensity)
variable (data : History F S r₁ u₀ Λ c d D m M₁ M K L l b J σ p hn hc x)
    (root : Root B (pulses b C n J match₀) σ p)
variable (check₀ : ShortPath F u₀ hn hc b σ p v y d₂)
    (res : Result B hn hc U σ p ε H₀)

def window (F : FlowData a T) (C : ℝ) := 2*Primitive.cap F C

def region (F : FlowData a T) (C : ℝ) : Set PhasePoint :=
  Metric.closedBall 0 (Primitive.cap F C)

theorem cap_size (F : FlowData a T) (cp : 1 ≤ C) :
    F.M*T ≤ Primitive.cap F C ∧ 0 < window F C := by
  have h := mul_le_of_le_one_right F.pos F.hT
  change F.C*T ≤ _ ∧ _
  unfold window Primitive.cap
  constructor <;> linarith [F.pos,F.base.hC0]

include data res in
lemma valid_pin (e : b.edge z o) (up : 2*H₀ ≤ R) :
    Frame.valid a T R (p o) ∧ (p o).1 ≤ B.t₁ := by
  have r := (data.pins _ _ e).1
  obtain ⟨_,_,h,_⟩ := data.stopped
  have m : (p o).1 ∈ Icc (-a) T := ⟨r.1,r.2.trans h.orbit.2.1⟩
  have q := flight (b:=b.change (U.forces p)) e m
  have k := (norm_sub_le ..).trans (add_le_add (res.dyn.bound o _ m) (res.dyn.bound z _ m))
  refine ⟨⟨m,?_⟩,r.2⟩
  rw [←q]
  exact k.trans (by rwa [←two_mul])

include lim data check₀ in
lemma path_pin (f : b.free s(v,y) o) : ‖(p o).2.1‖ ≤ Jump.width C n ∧ Bridge C n (p o) := by
  obtain ⟨_,k,_⟩ := (show b.free s(v,y) o from f)
  let j := treeParent b.G b.tree b.root o k
  have e : b.edge j o := ⟨k,rfl⟩
  obtain ⟨_,_,h,_⟩ := data.stopped
  exact displaced h (check₀.point j o e f) check₀.cost data.start
    lim.large lim.initial lim.space le_rfl rfl (data.pins _ _ e).2

end
end CoulombR12.ForceTree
