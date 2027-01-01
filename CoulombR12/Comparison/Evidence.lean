import CoulombR12.Comparison.Stopped

/-! Physical inputs retained from a stopped comparison. The true contact and the phase at zero follow from the original sample and the comparison on the prefix. -/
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

structure Evidence (F : FlowData a T) (u₀ : Graph.Settings) (hn : 3 ≤ n)
    (hc : B.cls = fun _ => 0) (U : Frame.Pulses b C n)
    (σ : V → Fin n) (p : V → RoughPin) (v y : V) (L R : ℝ) : Prop where
  ne : σ v ≠ σ y
  chord : (n:ℝ)^(-Monitor.α₀) ≤ Graph.values F.base u₀ (labels hn hc) s(σ v,σ y)
  strict : ∀ i ∈ b.inside s(v,y), Monitor.tree (· < ·) F u₀ (labels hn hc) (σ i) B.t₁
  accuracy : ∀ i ∈ b.inside s(v,y), ∀ t ∈ Icc 0 B.t₁,
    dist ((b.change (U.forces p)).run p i t) (history B t (σ i)) ≤ error n
  speed : ∀ i ∈ b.inside s(v,y), (b.change (U.forces p)).Bound p i L
  pins : ∀ i, b.free s(v,y) i → p i ∈ U.valid i ∧ Frame.valid a T R (p i) ∧
    (p i).1 ≤ B.t₁ ∧ ‖(p i).2.1‖ ≤ Jump.width C n ∧
    (b.ordinary U.H i → Bridge C n (p i))
  edge : ∀ i j, b.edge i j → U.H.Adj i j → b.free s(v,y) j →
    ∃ e : LocalEdge B, s(e.left,e.right) = s(σ i,σ j) ∧ strongPin B T u₀ e ∧
      U.Q j (p j) ≤ e.hatQ (p j).1

namespace Evidence
variable (g : Evidence F u₀ hn hc U σ p v y L R)
include g h

lemma zero (i) (j : i ∈ b.inside s(v,y)) :
    dist ((b.change (U.forces p)).initial p i) (x.val (σ i)) ≤ error n := by
  have a := g.accuracy i j 0 (left_mem_Icc.mpr h.pos.le)
  rw [Frame.origin,h.orbit.input] at a
  exact a

lemma near (f : b.B = Window.canonical F.toDensity) (i) (j : i ∈ b.inside s(v,y))
    (t : ℝ) (k : t ∈ Icc 0 B.t₁) :
    dist ((b.change (U.forces p)).position F.toDensity p i t) (B.x (σ i) t) ≤ error n := by
  unfold Frame.position
  rw [(b.change (U.forces p)).path_eq f _ _ (Icc_subset_Icc le_rfl h.first.mem.2 k)]
  have a := g.accuracy i j t k
  rw [Prod.dist_eq] at a
  exact (le_max_left ..).trans a

lemma date (facts : Facts A r₁ u₀ B) (f : b.B = Window.canonical F.toDensity)
    (e : 3*error n ≤ Jump.width C n) (l : v ∈ b.inside s(v,y)) (r : y ∈ b.inside s(v,y)) :
    ∃ t ∈ Icc 0 B.t₁, dist ((b.change (U.forces p)).position F.toDensity p v t)
      ((b.change (U.forces p)).position F.toDensity p y t) ≤ Jump.width C n := by
  obtain ⟨t,k,u⟩ := of_values h facts.contact g.ne g.chord
  exact ⟨t,k,close (g.near h f v l t k) (g.near h f y r t k) u e⟩

end Evidence

end
end CoulombR12.Comparison
