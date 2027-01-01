import CoulombR12.Monitor.Maxima
import CoulombR12.Monitor.Continuity

/-! Evaluation of the raising factor and the marked and unmarked
branches of the graph law on a Borel set. -/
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


lemma budget_meas (v : Fixed e₀) :
    Measurable fun x => Graph.budget (background F) u.ψ (e₀ x) :=
  (h.numbers.pow_const _).div (h.start_scale v)

lemma raised_meas (v : Fixed e₀) (m : Measurable t₀) (k : ∀ x, t₀ x ∈ Icc 0 T) :
    Measurable fun x => Graph.raised (background F) u (e₀ x) (t₀ x) := by
  have w := (h.physical v).read _ m k
  have a := h.start_scale v
  have b := (h.signal_read v).read _ m k
  have n := h.numbers
  have f : Measurable fun x => Graph.gain (background F) u (e₀ x) (t₀ x) := by
    unfold Graph.gain Graph.factor Graph.lamp Graph.ceiling
    exact Measurable.ite (measurableSet_le a (n.pow_const _))
      (measurable_const.add ((measurable_const.max (measurable_const.min
        (((measurable_const.mul b).div (measurable_const.mul a)).sub measurable_const))).mul
          (((n.pow_const (1/7:ℝ)).min a.inv).sub (measurable_const (a:=(1:ℝ)))))) measurable_const
  have c : Measurable fun x => Graph.toll (Q₀ x).N (e₀ x).initialScale u.κ u.a :=
    Measurable.ite (measurableSet_le a (n.pow_const _)) measurable_const measurable_const
  exact w.max ((n.pow c.neg).min (f.mul w))

lemma total (v : Fixed e₀) :
    Gauge T (fun x => Graph.total (background F) u (e₀ x)) :=
  ⟨fun x => ((h.setup x).toSetup.continuous_total (h.orbit x) u (e₀ x)).mono
    (fun _ => h.mem x), fun _ m k =>
      Measurable.ite (h.mark v) (h.budget_meas v) (h.raised_meas v m k)⟩

lemma law (v : Fixed e₀) {E : Set ℝ} (z : MeasurableSet E) :
    Gauge T (fun x t => (Graph.law (background F) u (e₀ x) t).real E) := by
  refine ⟨fun x => ((h.setup x).toSetup.continuous_law (h.orbit x) u (e₀ x) E).mono
    (fun _ => h.mem x),?_⟩
  intro t mt k
  have m := h.family.wt v (E:=fun _ => E) (measurable_snd z)
  have e (x) : (Graph.law (background F) u (e₀ x) (t x)).real E =
      if marked (background F) u.ψ (e₀ x)
      then Graph.budget (background F) u.ψ (e₀ x) / T * volume.real (E ∩ Icc 0 T)
      else Graph.ratio (background F) u (e₀ x) (t x) * Wt (e₀ x) T u.Tbar u.A E (t x) := by
    split
    · rename_i tag
      rw [Graph.law,ite_eq_left tag]
      exact Graph.uniform_apply (background F).hT
        ((h.setup x).toSetup.allot (background F) u.ψ (e₀ x)).le E
    · rename_i off
      exact (h.setup x).toSetup.plain off (h.mem x (k x)) E
  simp only [e]
  exact Measurable.ite (h.mark v) (((h.budget_meas v).div measurable_const).mul measurable_const)
    (((h.raised_meas v mt k).div ((h.physical v).read _ mt k)).mul (m.read _ mt k))

lemma quantiles (v : Fixed e₀) (p : ℝ) :
    Gauge T (fun x t => if marked (background F) u.ψ (e₀ x) then T*p
      else edgeQ (e₀ x) T u.Tbar u.A t p) := by
  have k := h.family.quantG v p
  refine ⟨fun x => ?_,fun _ m b => Measurable.ite (h.mark v) measurable_const (k.read _ m b)⟩
  by_cases tag : marked (background F) u.ψ (e₀ x)
  · simp only [tag,ite_true]; exact continuousOn_const
  simp only [tag,ite_false]; exact k.time x

end Survey
end
end CoulombR12.Monitor
