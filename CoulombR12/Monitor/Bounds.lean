import CoulombR12.Monitor.Stopped
import CoulombR12.Monitor.Continuity

/-! Endpoint bounds with the original strictness conventions. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit CoulombR3.Section2.PrefixMass
namespace CoulombR12.Monitor
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
open Passages
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C T Tbar A ψ c β γ r v s t Q a b L D : ℝ} {p : LocalTestParams} {P : GroupSystem n}
  {e f : LocalEdge P} {u : Graph.Settings} {r₁ : Coordinates.Range}

open Initial (background)
open Marks Sync
open CoulombR3.Section4.Marginal (Free)
variable {F : FlowData a T} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {Z : ℝ} {Λ : Finset ℝ} {l : Sym2 (Fin n) → LocalEdge P}

variable {w : Targets}


namespace Stopped
variable (h : Stopped F r₁ u D Z Λ w hn hc x)
include h

lemma cycles : ¬ loops (· < ·) F r₁ u (labels hn hc) P.t₁ :=
  last_loop h.setup.toSetup h.orbit h.pos fun t ht g => h.first.before t ht (.inr (.inr (.inl g)))

lemma launch (i : Fin n) :
    LaunchTest.test F.toDensity w.K w.L w.d w.D w.pieces (LaunchTest.fine n)
      (LaunchTest.actual F.origin.2 i x) P.t₁ ≤ LaunchTest.tolerance n ∧
    (tree (· < ·) F u (labels hn hc) i P.t₁ →
    LaunchTest.test F.toDensity w.K w.L w.d w.D w.pieces (LaunchTest.coarse n)
      (LaunchTest.actual F.origin.2 i x) P.t₁ ≤ LaunchTest.tolerance n) := by
  have a : 0 < LaunchTest.tolerance n :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
  have g := LaunchTest.stopped (P:=F.toDensity) (K:=w.K) (L:=w.L) (d:=w.d) (D:=w.D)
    (n:=w.pieces) (p:=LaunchTest.fine n) (q:=LaunchTest.coarse n)
    (X:=LaunchTest.actual F.origin.2 i x) (tree:={t | tree (· ≤ ·) F u (labels hn hc) i t})
    h.pos.le a (fun t ht z => h.first.before t ht (.inr (.inr (.inr (.inr ⟨i,z⟩)))))
  exact ⟨g.1,fun z => g.2 (left_tree h.setup.toSetup h.pos z)⟩

lemma actual (i : Fin n) (ht : t ∈ Icc 0 P.t₁) :
    LaunchTest.actual F.origin.2 i x t = P.x i t := by
  rw [LaunchTest.actual_apply _ _ _ (show t ∈ Icc 0 T from ⟨ht.1,ht.2.trans h.first.mem.2⟩),
    ← h.orbit.input, ← h.orbit.physical.realized ht]
  rfl

lemma complete (start : Graph.Start (background F) r₁ r₁.c u.ψ (trial F.extended n) x.val)
    (none : ¬fires F r₁ u D Z Λ w hn hc x P.t₁) :
    Strong.complete F.extended r₁ u D Z Λ x.val := by
  have e := h.first.hit.resolve_right none
  exact ⟨start,P,show Strong.IsOrbit _ _ T _ from e ▸ h.orbit,h.past⟩

end Stopped
end
end CoulombR12.Monitor
