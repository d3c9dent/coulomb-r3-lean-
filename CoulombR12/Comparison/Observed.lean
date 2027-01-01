import CoulombR12.Comparison.Represent

/-! The existing stopped-orbit and initial tests supply the actual launch inequality and a compatible continuation of every physical label. -/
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

include h in
theorem observed (v : Represents F k₀ D m) (g : Grouped F k₀ B H)
    (i : Fin n) (u : Monitor.tree (· < ·) F u₀ (labels hn hc) i B.t₁) :
    w.accepted m B.t₁ (LaunchTest.actual F.origin.2 i x) := by
  obtain ⟨Y,a,e⟩ := continued v g h.orbit.physical.size h.first.mem.2 i w.scale.target
  refine ⟨(h.launch i).2 u,Y,a,?_⟩
  intro t ht
  exact (e ht).trans (h.actual i ht).symm

theorem bulk (F : FlowData a T) (r₁ : Coordinates.Range) (u₀ : Graph.Settings) :
    ∀ᶠ n : ℕ in atTop, ∀ {B : GroupSystem n} {w : Targets} {D₀ Z : ℝ} {Λ : Finset ℝ}
      {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n},
      Stopped F r₁ u₀ D₀ Z Λ w hn hc x →
      Graph.Start F.base r₁ r₁.c u₀.ψ (trial F.extended n) x.val →
      r₁.δ' ≤ r₁.p.deltaStar → Graph.Terminal r₁ D₀ Z n →
      Grouped F (bulkKStar r₁.β) B (bulkStrongGraph B T u₀.A r₁.β) := by
  obtain ⟨_,_,_,_,n₀,b⟩ := proposition_bulk_proof.{0} F.base r₁.β r₁.γ
    r₁.hβ r₁.hβγ r₁.hγ r₁.C r₁.hC u₀.A u₀.ap r₁.c r₁.hc
  filter_upwards [eventually_ge_atTop n₀] with n i B w D₀ Z Λ hn hc x h l j t
  have p := (h.endpoint j t).2.2
  exact (b n i (trial F.extended n) x.val B.t₁ B h.orbit
    l.state l.sep l.probe p.tree p.arms).2.1


end
end CoulombR12.Comparison
