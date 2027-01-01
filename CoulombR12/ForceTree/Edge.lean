import CoulombR12.ForceTree.Layout

/-! Evaluate the measured token once and read both forces with their correct signs. -/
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
variable (lay : Layout l B u₀ b J σ) (match₀ : Matching J)
    (times : Measured b J hn hc σ p M)
    (val₀ : Primitive.Valid b B σ p D) (prep : Rays.Ready F A r₁ u₀ Λ M C n)
    (len : a = u₀.Tbar)

def prediction (b : Frame V a T) (J : SimpleGraph V) (B : GroupSystem n)
    (σ : V → Fin n) (p : V → RoughPin) (C : ℝ) :=
  ∀ v y, b.edge v y → J.Adj v y → Impulse B a T C (σ y) (σ v) (p y)

include h lay facts times val₀ prep len in
theorem generate (rel : b.edge v y) (j : J.Adj v y) :
    Impulse B a T C (σ y) (σ v) (p y) ∧
    Kick.speed (n:ℝ) (p y) = (labels hn hc s(σ v,σ y)).hatQ (p y).1 := by
  have ne := lay.inj.ne j.ne
  obtain ⟨u,r⟩ := times _ _ rel j
  have t := (val₀ _ _ rel).1
  rw [len] at t
  have eq := labels_spec hn hc s(σ v,σ y) (by simpa using ne)
  obtain ⟨i,q⟩ := Rays.emit h facts (hard h ne (lay.kept j)) prep t r
    (eq.trans (show s(σ v,σ y) = s(σ y,σ v) from Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)))
  rw [←u] at i q
  exact ⟨i,q⟩

include match₀ in
lemma signs (rel : b.edge v y) (j : J.Adj v y) (p : V → RoughPin) (C : ℝ) :
    let g := ((pulses b C n J match₀).forces p).force
    g v = -Kick.force n T (p y) ∧ g y = Kick.force n T (p y) := by
  obtain ⟨w,rfl⟩ := rel
  let U := pulses b C n J match₀
  exact roughIncident_signs b.G b.tree b.root J U.F U.int match₀ p ⟨w,rfl,j⟩

include match₀ in
theorem accepted (size : B.N = n) (d : prediction b J B σ p C) (v : V) :
    p v ∈ (pulses b C n J match₀).valid v := by
  rintro ⟨y,w,rfl,e⟩
  have m := (d _ _ ⟨w,rfl⟩ e).valid
  rw [size] at m
  exact m

end
end CoulombR12.ForceTree
