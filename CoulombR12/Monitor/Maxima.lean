import CoulombR12.Monitor.Read
import CoulombR12.Monitor.Survey

/-! Monitoring the closest approach and the two primitive norms.
The maxima of the two norms have independent maximizing dates. -/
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

open Individual

lemma running_gauge {X : Type} [MeasurableSpace X] {g f : X → ℝ → ℝ} (tn : 0 ≤ T)
    (c : Gauge T f)
    (b : ∀ x t, t ∈ Icc 0 T → (∃ u ∈ Icc 0 t, f x u = g x t) ∧
      ∀ u ∈ Icc 0 t, f x u ≤ g x t) : Gauge T g := by
  refine ⟨fun x => Marks.running tn (c.time x) (b x),?_⟩
  intro t m k
  let h (x : X) (z : ℝ) := f x (clampAt 0 (t x) z)
  have v x z : clampAt 0 (t x) z ∈ Icc 0 T :=
    Icc_subset_Icc_right (k x).2 (clamp_mem (k x).1 z)
  apply maximum_read (g:=h)
  · exact fun x => (c.time x).comp_continuous (f:=clampAt 0 (t x))
      (by unfold clampAt; fun_prop) (v x)
  · exact fun z => c.read _ ((measurable_const.max measurable_const).min m) (fun x => v x z)
  · intro x
    obtain ⟨z,p,q⟩ := (b x _ (k x)).1
    exact ⟨z,by unfold h; rw [clamp_on p,q]⟩
  exact fun x z => (b x _ (k x)).2 _ (clamp_mem (k x).1 z)

namespace Survey
variable (h : Survey F u Q₀)
include h

lemma mem (x : Free n) (ht : t ∈ Icc 0 T) : t ∈ Icc 0 (Q₀ x).t₁ := by
  rw [(h.orbit x).finish]; exact ht

lemma mag (i j : Fin n) :
    Gauge T fun x => magnitude (background F) (Q₀ x) i j := by
  refine running_gauge (f:=fun x t => ‖Individual.g (background F) (Q₀ x) i j t‖)
    F.origin.2 ⟨fun x => (continuousOn_bulkRemainderIntegral (h.orbit x) i {j}).norm,?_⟩
    (fun x t m => Individual.size (h.orbit x) i j m.1 (h.mem x m).2)
  exact fun _ m k => (Measured.primitive (V:=background F) h.family.toPaths rfl i {j} m
    (fun x => h.mem x (k x))).norm

lemma signal_read (v : Fixed e₀) :
    Gauge T fun x t => signal (background F) (e₀ x) t := by
  obtain ⟨i,j,l,r⟩ := v
  simp only [signal,l,r]
  exact (h.mag i j).add (h.mag j i)

lemma radius_read (v : Fixed e₀) :
    Gauge T fun x => Repeat.radius (e₀ x) := by
  refine ⟨fun x => (trace (h.setup x).h0 (e₀ x)).cont.mono (fun _ => h.mem x),?_⟩
  obtain ⟨i,j,l,r⟩ := v
  intro t m k
  change Measurable fun x => (Q₀ x).r (e₀ x).left (e₀ x).right (t x)
  simp only [l,r]
  exact h.family.dist i j m fun x => h.mem x (k x)

lemma height_read (v : Fixed e₀) :
    Gauge T fun x => height (Q₀ x).N (e₀ x).initialScale (Repeat.radius (e₀ x)) := by
  refine ⟨fun x => (trace (h.setup x).h0 (e₀ x)).cont_height.mono (fun _ => h.mem x),?_⟩
  exact fun t m k => ((h.numbers.mul (((h.radius_read v).read t m k).pow_const 2)).mul
    (h.start_scale v)).inv

lemma peak_read (v : Fixed e₀) : Gauge T fun x => top (e₀ x) := by
  refine running_gauge F.origin.2 (h.height_read v) ?_
  intro x t m
  have f := (trace (h.setup x).h0 (e₀ x)).crop (h.mem x m)
  exact ⟨⟨_,f.first_mem,rfl⟩,fun _ a => f.maximum a⟩

end Survey
end
end CoulombR12.Monitor
