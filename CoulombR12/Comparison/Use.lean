import CoulombR12.Comparison.Evidence

/-! Obtain the two history-dependent parts of the hard-edge restriction from the true stopped sample. -/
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

theorem pair (facts : Facts A r₁ u₀ B) (f : b.B = Window.canonical F.toDensity)
    (sc : Sizes F.toDensity a C n) (l : b.edge o z) (k : U.H.Adj o z)
    (q : b.free s(v,y) z) (r : roughDelta n ≤ U.Q z (p z)) :
    (b.change (U.forces p)).thin F.toDensity p o z n B.t₁ (cell T F.C) (slope A) := by
  obtain ⟨e,eq,a,u⟩ := g.edge o z l k q
  have pos : 0 < (n:ℝ) := zero_lt_one.trans_le sc.one
  refine (b.change (U.forces p)).thin_of (Real.rpow_pos_of_pos pos _) (slope_pos A)
    (facts.separation h.pos.le a (p z).1) (fun _ _ => norm_nonneg _) (r.trans u) ?_
  intro t ht
  exact relative eq (g.near h f o (b.inside_parent l q) t ht) (g.near h f z q.1 t ht) sc.pair

theorem launch (facts : Facts A r₁ u₀ B) (f : b.B = Window.canonical F.toDensity)
    (u : Represents F (bulkKStar r₁.β) D m)
    (i) (hi : i ∈ b.inside s(v,y)) (j) (hj : j ∈ b.inside s(v,y)) (z : R3)
    (k : ‖z‖ ≤ Jump.width C n) :
    (w.gate m).Prefix ((b.change (U.forces p)).path F.toDensity p i) z
      ((b.change (U.forces p)).position F.toDensity p j) B.t₁ := by
  have a₁ (o) (e : o ∈ b.inside s(v,y)) :=
    observed w h u facts.groups (σ o) (g.strict o e)
  have b₁ (o) (e : o ∈ b.inside s(v,y)) (t : ℝ) (l : t ∈ Icc 0 B.t₁) :
      dist ((b.change (U.forces p)).position F.toDensity p o t)
        (LaunchTest.actual F.origin.2 (σ o) x t) ≤ error n := by
    rw [h.actual _ l]
    exact g.near h f o e t l
  exact w.on_prefix (V₂:=(b.change (U.forces p)).path F.toDensity p j)
    h.first.mem (a₁ i hi) (a₁ j hj) (b₁ i hi) (b₁ j hj) k

end Evidence

end
end CoulombR12.Comparison
