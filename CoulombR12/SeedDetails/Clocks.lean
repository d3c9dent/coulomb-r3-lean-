import CoulombR12.SeedDetails.Conditional
import CoulombR12.Seeds.Disintegrate

/-! Measurability for the actual observation, with no projection of the admissible set before conditioning. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SeedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Reduction.Blocks Coordinates.Replay
open TreeVolume (Ed Times bridges lost label)
open FirstEquality (omitted chords mem_chords mapped_edges)
open Specification (insideCost omitted_if chord_image outer_count)
variable {n : ℕ} {H : Full n} {w : Coordinates.Range} {a₀ : Specification.Route w H}

open Passages
open Passages.Angles (Calibration)
open Seeds (clocks invFactor raw treeLaw)
open FirstEquality (fixed_edge mem_label)
open Specification (omittedIntegral)
variable {a σ D Z β M d : ℝ} {A : Graph.Settings} {F : FlowData a σ}
  {cal : Calibration F.base} {z₀ : Monitor.Targets} {Λ : Finset ℝ} {X₀ : Set (State n)}
  (obs : Monitor.Observation F w A D Z Λ z₀ β X₀) (len : a = A.Tbar)
  (sch : ∀ x : X₀, Dates.Schedule cal A w.p d M (obs.paths x))

include len in
lemma family (a₀ : Specification.Route w H) (M : ℝ) (j : Sym2 (Fin n)) (m : j ∈ H.edgeSet) :
    Draws.Family (fun x => clocks w F.base A M a₀ obs.hn (obs.hc x) j) :=
  (Draws.book obs len).fresh (fixed_edge obs.hn obs.hc m) w a₀.i M

include len in
lemma inverse_measurable (a₀ : Specification.Route w H) :
    Measurable fun x => invFactor w F.base A a₀ obs.hn (obs.hc x) := by
  unfold invFactor Restriction.inverse
  refine Finset.measurable_prod _ (fun j _ => ?_)
  exact ((Draws.book obs len).total
    (fixed_edge obs.hn obs.hc (mem_label a₀.span j))).inv.ennreal_ofReal

include len sch in
theorem event_kernel (a₀ : Specification.Route w H) {K : Set (X₀ × Pins.Times n)}
    (mk : MeasurableSet K) :
    Measurable fun y : X₀ × Times a₀.q =>
      omittedIntegral a₀.q (clocks w F.base A M a₀ obs.hn (obs.hc y.1)) (Prod.mk y.1 ⁻¹' K) y.2 := by
  let μ (x : X₀) := clocks w F.base A M a₀ obs.hn (obs.hc x)
  have f : ∀ x j, IsFiniteMeasure (μ x j) := fun x =>
    Chords.clock_finite (sch x).setup F.base A w a₀.i M _
  exact conditional_measurable (μ:=μ) (fun x => Seeds.clocks_pos (sch x) a₀)
    (family obs len a₀ M) a₀.q mk

include len sch in
theorem tree_average (a₀ : Specification.Route w H) {K : Set (X₀ × Pins.Times n)}
    (mk : MeasurableSet K) {B₀ : X₀ → ℝ≥0∞} (mb : Measurable B₀) :
    Measurable fun x => ∫⁻ t, raw w F.base A M a₀ obs.hn (obs.hc x) (Prod.mk x ⁻¹' K) (B₀ x) t
      ∂treeLaw w F.base A M a₀ obs.hn (obs.hc x) := by
  let μ (x : X₀) := clocks w F.base A M a₀ obs.hn (obs.hc x) ∘ label a₀.q
  have f : ∀ x j, IsFiniteMeasure (μ x j) := fun x j =>
    Chords.clock_finite (sch x).setup F.base A w a₀.i M _ (label a₀.q j)
  have g := Draws.product (μ:=μ) fun j => family obs len a₀ M _ (mem_label a₀.span j)
  have h : Measurable (fun x : X₀ =>
      invFactor w F.base A a₀ obs.hn (obs.hc x) * min (B₀ x) 1) :=
    (inverse_measurable obs len a₀).mul (mb.min measurable_const)
  let u : X₀ × Times a₀.q → ℝ≥0∞ := fun y =>
    raw w F.base A M a₀ obs.hn (obs.hc y.1) (Prod.mk y.1 ⁻¹' K) (B₀ y.1) y.2
  have hu : Measurable u := (h.comp (show Measurable (Prod.fst : X₀ × Times a₀.q → X₀) from measurable_fst)).mul
    (event_kernel obs len sch a₀ mk)
  exact Seeds.weighted (μ:=fun x => Measure.pi (μ x)) (f:=u) g hu

end
end CoulombR12.SeedDetails
