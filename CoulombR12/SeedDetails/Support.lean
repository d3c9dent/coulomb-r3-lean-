import CoulombR12.SeedDetails.Clocks

/-! The conditional probability is Borel and vanishes outside the same compact projection. -/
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

open TreeVolume (project)

def retain (q : Coordinates.Range.Branch H) (y : X₀ × Pins.Times n) : X₀ × Times q :=
  (y.1,project q y.2)

lemma continuous_retain (q : Coordinates.Range.Branch H) :
    Continuous (retain (X₀:=X₀) q) := by
  have c : Continuous (project q) :=
    continuous_pi fun j => continuous_apply (label q j)
  exact continuous_fst.prodMk (c.comp continuous_snd)

theorem projected (q : Coordinates.Range.Branch H) {K : Set (X₀ × Pins.Times n)}
    (c : IsCompact K) :
    IsCompact (retain q '' K) ∧ ∀ μ : X₀ → Sym2 (Fin n) → Measure ℝ,
      Function.support (fun y : X₀ × Times q =>
        omittedIntegral q (μ y.1) (Prod.mk y.1 ⁻¹' K) y.2) ⊆ retain q '' K := by
  refine ⟨c.image (continuous_retain q),fun μ y h => ?_⟩
  change omittedIntegral q (μ y.1) (Prod.mk y.1 ⁻¹' K) y.2 ≠ 0 at h
  obtain ⟨r,b⟩ := nonempty_of_measure_ne_zero h
  exact ⟨(y.1,Specification.stitch q (y.2,r)),b,Prod.ext rfl
    (Specification.project_stitch q y.2 r)⟩

include len sch in
theorem on_compact (a₀ : Specification.Route w H) {K : Set (X₀ × Pins.Times n)}
    (c : IsCompact K) :
    let p := fun y : X₀ × Times a₀.q =>
      omittedIntegral a₀.q (clocks w F.base A M a₀ obs.hn (obs.hc y.1)) (Prod.mk y.1 ⁻¹' K) y.2
    Measurable p ∧ IsCompact (retain a₀.q '' K) ∧ Function.support p ⊆ retain a₀.q '' K := by
  exact ⟨event_kernel obs len sch a₀ c.measurableSet, (projected a₀.q c).1,
    (projected a₀.q c).2 (fun x => clocks w F.base A M a₀ obs.hn (obs.hc x))⟩

end
end CoulombR12.SeedDetails
