import CoulombR12.SeedDetails.Factor

/-! The displayed two-stage bound for any sample law, before taking the majorant over exterior histories. -/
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

def coefficient (H : Full n) (δ : ℝ) :=
  2*(40:ℝ≥0∞)^H.edgeSet.ncard * power n δ

include sch compat zeta in
theorem inserted (K : Set (X₀ × Pins.Times n)) (B₀ : X₀ → ℝ≥0∞) (π : Measure X₀) (ε : ℝ) :
    coefficient H (ε+w.α*extra a₀) *
        (∫⁻ x, ∫⁻ t, placed obs a₀ M K B₀ x t
          ∂treeLaw w F.base A M a₀ obs.hn (obs.hc x) ∂π) ≤
    coefficient H (ε+(w.α+w.ζ)*extra a₀) *
        (∫⁻ x, ∫⁻ t, raw w F.base A M a₀ obs.hn (obs.hc x) (Prod.mk x ⁻¹' K) (B₀ x) t
          ∂treeLaw w F.base A M a₀ obs.hn (obs.hc x) ∂π) := by
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := obs.hn;omega)
  have f : power n (w.ζ*extra a₀) ≠ ⊤ := ENNReal.ofReal_ne_top
  have e : coefficient H (ε+(w.α+w.ζ)*extra a₀) =
      coefficient H (ε+w.α*extra a₀) * power n (w.ζ*extra a₀) := by
    rw [coefficient,add_mul,←add_assoc,power_plus h,←mul_assoc,coefficient]
  rw [e,mul_assoc,←lintegral_const_mul' _ _ f]
  refine mul_le_mul_right (lintegral_mono fun x => ?_) _
  rw [←lintegral_const_mul' _ _ f]
  exact lintegral_mono (pointwise obs sch compat zeta K B₀ x)

end
end CoulombR12.SeedDetails
