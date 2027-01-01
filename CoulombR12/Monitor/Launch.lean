import CoulombR12.Monitor.Survey

/-! Closed-time Borel detection of both launch tests on Free n. -/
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

open FirstEquality
open Stop (Gauge Detect Pairs asEdge fixed_pair)
variable {Q₀ : Free n → GroupSystem n} {e₀ : (x : Free n) → LocalEdge (Q₀ x)}
    {t₀ : Free n → ℝ} {ℓ : ℝ}


structure Targets.Valid (w : Targets) : Prop where
  range : LaunchTest.Range w.K w.L
  coef : 0 ≤ w.D

theorem launch_read (F : FlowData a T) (hw : w.Valid) (p : ℝ) (i : Fin n) :
    Gauge T (fun x => LaunchTest.test F.toDensity w.K w.L w.d w.D w.pieces p
      (LaunchTest.actual F.origin.2 i x)) := by
  refine ⟨fun x => (LaunchTest.continuous ..).continuousOn,?_⟩
  intro t m _
  apply measurable_of_Ici
  exact fun c => (measurable_id.prodMk m)
    (LaunchTest.sample_closed F.toDensity F.origin.2 i hw.range hw.coef w.pieces w.d p c).measurableSet

namespace Survey
variable (h : Survey F u Q₀)
include h

theorem tree_detect (i : Fin n) :
    Detect T fun x => tree (· ≤ ·) F u (labels h.hn (h.one x)) i := by
  unfold tree
  apply Detect.some
  intro H
  refine (Detect.const _).both ((Detect.const _).both
    ((Detect.const _).both ((Detect.const _).both ?_)))
  apply Detect.take
  intro j m
  refine ((Gauge.fixed (h.numbers.pow_const _)).le
    (h.physical (fixed_edge h.hn h.one m))).both ?_
  let E := H.edgeSet.toFinite.toFinset
  have e : Detect T (fun x t => ∀ k ∈ E, k ≠ j →
      marked (background F) u.ψ (labels h.hn (h.one x) k) ∨
      (Q₀ x).N^(-2*α₀) ≤ Graph.realMass (background F) u (labels h.hn (h.one x) k) t) := by
    apply Detect.each
    intro k v
    by_cases a : k = j
    · simp only [a,ne_eq,not_true,false_implies]
      exact Detect.const _
    simp only [ne_eq,a,not_false_eq_true,true_implies]
    have f := fixed_edge h.hn h.one ((Set.Finite.mem_toFinset _).mp v)
    exact (Detect.known (h.mark f)).either ((Gauge.fixed (h.numbers.pow_const _)).le (h.physical f))
  exact e.congr fun _ _ _ => by simp only [E,Set.Finite.mem_toFinset]

theorem launch_detect (hw : w.Valid) :
    Detect T fun x => launching F u w (labels h.hn (h.one x)) x :=
  Detect.some fun i => ((Gauge.const _).le (launch_read F hw _ i)).either
    ((h.tree_detect i).both ((Gauge.const _).le (launch_read F hw _ i)))

end Survey
end
end CoulombR12.Monitor
