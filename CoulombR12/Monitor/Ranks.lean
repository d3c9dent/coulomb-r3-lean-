import CoulombR12.Monitor.Weights

/-! The distinguished set is determined by full reference flights.
Both its indicator and the stamped sums are Borel. -/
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

namespace Survey
variable (h : Survey F u Q₀)
include h


lemma flags (j : Sym2 (Fin n)) :
    Known fun x => j ∈ Graph.flags (background F) u.ψ (labels h.hn (h.one x)) := by
  simp only [Graph.flags,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases l : j.IsDiag
  · simp only [l,not_true,false_and]; exact Known.const _
  exact (Known.const _).both (h.mark (fixed_label h.hn h.one l))

lemma price (D Z : ℝ) (H : Pins.Graphs n) (m : Measurable t₀) (k : ∀ x, t₀ x ∈ Icc 0 T) :
    Measurable fun x => Graph.price (background F) u D Z h.hn (labels h.hn (h.one x)) (t₀ x) H := by
  have hn := h.hn
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold Graph.price
  apply weightB _ _ H (Real.rpow_pos_of_pos np _)
  · exact fun _ z => (h.total (fixed_edge h.hn h.one z)).read _ m k
  · exact fun x _ _ => ((h.setup x).toSetup.total_pos _ _ _ (h.mem x (k x))).le
  exact fun _ z i => (h.law (fixed_edge h.hn h.one z)
    (Graph.bin_meas (background F).hT (by exact_mod_cast hn : 3 ≤ (n:ℝ)) i)).read _ m k

lemma rank (D Z : ℝ) (g : ℕ) :
    Gauge T fun x => Graph.rank (background F) u D Z h.hn (labels h.hn (h.one x)) g := by
  refine ⟨fun x => ((h.setup x).toSetup.continuous_rank (h.orbit x) u D Z h.hn _ _).mono
    (fun _ => h.mem x),?_⟩
  exact fun _ m k => rankB _ _ (fun H => h.price D Z H m k) h.flags g

lemma crosses (r : Coordinates.Range) (D Z : ℝ) :
    Detect T fun x => Graph.cross r (background F) u D Z h.hn (labels h.hn (h.one x)) := by
  have d : Detect T fun x t => ∃ g ∈ Finset.range (r.R+1),
      boundAt r n g ≤ Graph.rank (background F) u D Z h.hn (labels h.hn (h.one x)) g t :=
    Detect.any fun g _ => (Gauge.const _).le (h.rank D Z g)
  exact d.congr fun _ _ _ => by simp only [Graph.cross,Finset.mem_range,Nat.lt_succ_iff]

end Survey
end
end CoulombR12.Monitor
