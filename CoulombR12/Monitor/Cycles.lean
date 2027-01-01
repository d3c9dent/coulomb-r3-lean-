import CoulombR12.Monitor.Weights

/-! Closed tests of both types of cycles, with marked quantiles. -/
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

open SimpleGraph

namespace Survey
variable (h : Survey F u Q₀)
include h

lemma span (C : Finset (Sym2 (Fin n))) (z : C.Nonempty)
    (off : ∀ j ∈ C, ¬j.IsDiag) :
    Gauge T fun x t => cycleSpan (quant F u (labels h.hn (h.one x)) t) C z *
      cycleMinWeight (Graph.sums (background F) u (labels h.hn (h.one x)) t) C z := by
  let f := fun j (b : ℝ) x (t : ℝ) => quant F u (labels h.hn (h.one x)) t j b
  have m (j) (a : j ∈ C) (b) : Gauge T (f j b) := h.quantiles (fixed_label h.hn h.one (off j a)) b
  exact ((Gauge.sup (u:=fun j => f j (3/4)) z (fun j a => m j a _)).sub
    (Gauge.inf (u:=fun j => f j (1/4)) z (fun j a => m j a _))).mul
    (Gauge.inf (u:=fun j x => Graph.total (background F) u (labels h.hn (h.one x) j))
      z (fun j a => h.total (fixed_label h.hn h.one (off j a))))

lemma cycle (k : ℕ) (a b ε : ℝ) :
    Detect T fun x t => Test (· ≤ ·) ⊤ (quant F u (labels h.hn (h.one x)) t)
      (Graph.sums (background F) u (labels h.hn (h.one x)) t) k a b ε := by
  unfold Test
  apply Detect.take
  intro C l
  have off : ∀ j ∈ C, ¬j.IsDiag :=
    fun _ m => not_isDiag_of_mem_edgeSet ⊤ (PinMoment.loop_in l m)
  have z : C.Nonempty := Finset.card_pos.mp (by have := loop_card l; omega)
  simp only [exists_prop_of_true z]
  refine ((Gauge.const _).le (h.span C z off)).both (Detect.either ?_ ?_)
  · refine (Detect.const _).both (Detect.each fun i m => ?_)
    exact (Gauge.const _).le (h.total (fixed_label h.hn h.one (off i m)))
  apply Detect.some
  intro H
  refine (Detect.const _).both ((Detect.const _).both ((Detect.const _).both ((Detect.const _).both ?_)))
  let E := H.edgeSet.toFinite.toFinset
  have v := Detect.each (D:=E) (r:=fun i x t => a ≤ Graph.sums (background F) u (labels h.hn (h.one x)) t i)
    (fun i m => (Gauge.const _).le (h.total (fixed_edge h.hn h.one ((Set.Finite.mem_toFinset _).mp m))))
  exact v.congr fun _ _ _ => by simp only [E,Set.Finite.mem_toFinset]

lemma loopHit (r : Coordinates.Range) :
    Detect T fun x => loops (· ≤ ·) F r u (labels h.hn (h.one x)) :=
  Detect.any fun _ _ => Detect.any fun _ _ => h.cycle _ _ _ _


end Survey
end
end CoulombR12.Monitor
