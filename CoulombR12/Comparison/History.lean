import CoulombR12.Comparison.Use

/-! Recover every projected history requirement from the signed physical comparison at the common stop. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Comparison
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

variable (w : Check F S c d D C n)
  (h : Stopped F r₁ u₀ D₀ Z Λ (monitor F S c d D m n) hn hc x)

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

namespace Evidence
variable (g : Evidence F u₀ hn hc U σ p v y L R)
include g h

theorem story (facts : Facts A r₁ u₀ B) (f : b.B = Window.canonical F.toDensity)
    (u : Represents F (bulkKStar r₁.β) D m)
    (core : ∀ i, x.val i ∈ Initial.inner F S n)
    (cp : 1 ≤ C) (fit : 3*error n ≤ Jump.width C n)
    (l : v ∈ b.inside s(v,y)) (r : y ∈ b.inside s(v,y)) :
    U.Story (w.gate m) s(v,y) p v y L R (cell T F.C) (slope A) B.t₁ := by
  refine ⟨⟨h.first.mem,?_,g.speed,?_,g.launch w h facts f u,g.date h facts f fit l r⟩,
    fun i t => (g.pins i t).1,fun _ _ a b q => g.pair h facts f w.scale a b q⟩
  · intro i hi
    obtain ⟨j,k,z,o,a⟩ := g.pins _ hi
    exact ⟨k,z,o,signed_pin w.scale (zero_le_one.trans cp) U hi j k.1.1 a⟩
  intro i hi
  exact w.initial_phase m (core (σ i)) (g.zero h i hi)

end Evidence

end
end CoulombR12.Comparison
