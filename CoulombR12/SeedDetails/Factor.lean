import CoulombR12.SeedDetails.Clocks

/-! The cap factor on the specified measurable event, before and after the exterior charge. -/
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
open FirstEquality (power power_plus power_le)
open Seeds (extra graphOf)
open Passages.Graph (sums)
variable {k : ℕ}
  (compat : ∀ x : X₀, Seeds.Compatible w F.base A β k obs.hn (obs.hc x) a₀)
  (zeta : A.ζ = w.ζ)

def factor (a₀ : Specification.Route w H) (x : X₀) :=
  let l := labels obs.hn (obs.hc x)
  let t := (obs.paths x).t₁
  ENNReal.ofReal (capFactor ((n:ℝ)^A.ζ) (sums F.base A l t) H *
      (∏ e ∈ omitted a₀.q, sums F.base A l t e) /
      Extraction.massOf F.base A t l (graphOf a₀))

include sch compat zeta in
theorem cut (x : X₀) :
    factor obs a₀ x ≤ power n (w.ζ*extra a₀)*invFactor w F.base A a₀ obs.hn (obs.hc x) := by
  refine (Seeds.cap (sch x) (compat x) zeta).trans (mul_le_mul_left ?_ _)
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := obs.hn;omega)
  have l : (Chords.outside a₀.q a₀.J).card ≤ extra a₀ := by
    rw [Seeds.outer]; exact Nat.le_add_right ..
  exact power_le h (mul_le_mul_of_nonneg_left (by exact_mod_cast l)
    (by linarith [w.hz,w.p.hlam_pos]))

def placed (a₀ : Specification.Route w H) (M : ℝ) (K : Set (X₀ × Pins.Times n))
    (B₀ : X₀ → ℝ≥0∞) (x : X₀) (t : Times a₀.q) : ℝ≥0∞ :=
  factor obs a₀ x * min (B₀ x) 1 *
    omittedIntegral a₀.q (clocks w F.base A M a₀ obs.hn (obs.hc x)) (Prod.mk x ⁻¹' K) t

include sch compat zeta in
theorem pointwise (K : Set (X₀ × Pins.Times n)) (B₀ : X₀ → ℝ≥0∞) (x : X₀) (t : Times a₀.q) :
    placed obs a₀ M K B₀ x t ≤ power n (w.ζ*extra a₀) *
      raw w F.base A M a₀ obs.hn (obs.hc x) (Prod.mk x ⁻¹' K) (B₀ x) t := by
  unfold placed raw
  refine (mul_le_mul_left (mul_le_mul_left (cut obs sch compat zeta x) _) _).trans ?_
  simp only [mul_assoc, le_refl]

end
end CoulombR12.SeedDetails
