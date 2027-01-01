import CoulombR12.ForceTree.Measured
import CoulombR12.ForceTree.Displacement

/-! Fix both cuts at the same constants, before the graph or the history is selected. -/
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

def Control (l : Level) (F : FlowData a T) (r₁ : Coordinates.Range)
    (u₀ : Graph.Settings) (n : ℕ) :=
  ∀ {B : GroupSystem n} {w : Targets} {D₀ Z : ℝ} {Λ : Finset ℝ}
    {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n},
    Stopped F r₁ u₀ D₀ Z Λ w hn hc x →
    Graph.Start F.base r₁ r₁.c u₀.ψ (trial F.extended n) x.val →
    r₁.δ' ≤ r₁.p.deltaStar → Graph.Terminal r₁ D₀ Z n → Accurate l F r₁ u₀ B

theorem control (l : Level) (F : FlowData a T) (r₁ : Coordinates.Range)
    (u₀ : Graph.Settings) : ∀ᶠ n : ℕ in atTop, Control l F r₁ u₀ n := by
  obtain ⟨_,_,q⟩ := Primitive.accurate l F r₁ u₀
  filter_upwards [q] with n p B w D₀ Z Λ hn hc x h s d t
  exact (p h s d t).1

structure Limits (F : FlowData a T) (A : Calibration F.base)
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (Λ : Finset ℝ)
    (C M₁ M K L : ℝ) (n : ℕ) : Prop where
  ready : Rays.Ready F A r₁ u₀ Λ M₁ C n
  facts : Comparison.Controls A r₁ u₀ n
  length : a = u₀.Tbar
  large : 1 ≤ C
  initial : 2*F.base.C0 ≤ C
  space : Room C L n
  fee : 0 ≤ L
  main : Control full F r₁ u₀ n ∧ Fine full F r₁ M K L n (error n)
  coarse : Control reduced F r₁ u₀ n ∧ Fine reduced F r₁ M K L n (Route.coarse n)

theorem limits (F : FlowData a T) (A : Calibration F.base)
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings)
    (supply : A.Supply.{0} r₁.β) (len : a = u₀.Tbar)
    (sm : 100*u₀.ψ ≤ 1/3) (eps : A.tol ≤ u₀.ε)
    (pos : ∀ x ∈ Λ, 0 < x) (cen : 0 ≤ M₁) :
    ∀ᶠ C : ℝ in atTop, ∀ (M K L : ℝ), 0 ≤ K → 0 ≤ L →
      ∀ᶠ n : ℕ in atTop, Limits F A r₁ u₀ Λ C M₁ M K L n := by
  have bt : u₀.Tbar ≤ 1 := len ▸ F.haT.trans F.hT
  filter_upwards [Rays.ready F A r₁ u₀ supply bt sm eps pos cen,
    eventually_ge_atTop 1,eventually_ge_atTop (2*F.base.C0)] with C ready big ini M K L kp lp
  filter_upwards [ready,Comparison.controls F r₁ u₀ supply,room big lp,
    control full F r₁ u₀,control reduced F r₁ u₀,both F r₁ M kp lp]
    with n p u r i j w
  exact ⟨p,u,len,big,ini,r,lp,⟨i,w.1⟩,j,w.2⟩

end
end CoulombR12.ForceTree
