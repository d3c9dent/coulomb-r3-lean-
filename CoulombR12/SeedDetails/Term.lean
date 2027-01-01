import CoulombR12.SeedDetails.FullBill

/-! Disintegrate the actual joint term and integrate the result with respect to the original sample law. -/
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

include sch compat in
theorem term (x : X₀) {J : Pins.Request n} (slot : J.slot = a₀.i)
    {K : Set (X₀ × Pins.Times n)} (mk : MeasurableSet K) (B₀ : X₀ → ℝ≥0∞) (ε : ℝ) :
    Seeds.contribution w F.base A ε M obs.hn (obs.hc x) (graphOf a₀) H J
        (Prod.mk x ⁻¹' K) (B₀ x) =
      coefficient H (ε+w.α*extra a₀) *
        ∫⁻ t, placed obs a₀ M K B₀ x t ∂treeLaw w F.base A M a₀ obs.hn (obs.hc x) := by
  have eq : Dates.draws F.base A w (labels obs.hn (obs.hc x)) M J =
      clocks w F.base A M a₀ obs.hn (obs.hc x) := by rw [Dates.draws,slot];rfl
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := obs.hn;omega)
  have r : ∀ j, IsFiniteMeasure (clocks w F.base A M a₀ obs.hn (obs.hc x) j) :=
    Chords.clock_finite (sch x).setup F.base A w a₀.i M _
  have f : factor obs a₀ x * min (B₀ x) 1 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt ((min_le_right ..).trans_lt ENNReal.one_lt_top))
  have front : ENNReal.ofReal (2*(n:ℝ)^ε) = 2*power n ε := by
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,power]
  unfold placed treeLaw
  rw [Seeds.contribution,eq,Specification.joint_projection a₀.span _ (Seeds.clocks_pos (sch x) a₀)
      (measurable_prodMk_left mk),←mul_assoc (ENNReal.ofReal (Seeds.bill ..)),
      full_bill obs sch compat x,coefficient,power_plus np,lintegral_const_mul' _ _ f,front]
  ring

include sch compat zeta in
theorem contribution_bound {J : Pins.Request n} (slot : J.slot = a₀.i)
    {K : Set (X₀ × Pins.Times n)} (mk : MeasurableSet K) (B₀ : X₀ → ℝ≥0∞) (π : Measure X₀)
    (ε : ℝ) :
    (∫⁻ x, Seeds.contribution w F.base A ε M obs.hn (obs.hc x) (graphOf a₀) H J
        (Prod.mk x ⁻¹' K) (B₀ x) ∂π) ≤
    coefficient H (ε+(w.α+w.ζ)*extra a₀) *
        (∫⁻ x, ∫⁻ t, raw w F.base A M a₀ obs.hn (obs.hc x) (Prod.mk x ⁻¹' K) (B₀ x) t
          ∂treeLaw w F.base A M a₀ obs.hn (obs.hc x) ∂π) := by
  have h : coefficient H (ε+w.α*extra a₀) ≠ ⊤ := by unfold coefficient power;finiteness
  refine le_trans (le_of_eq ?_) (inserted obs sch compat zeta K B₀ π ε)
  rw [←lintegral_const_mul' _ _ h]
  exact lintegral_congr fun x => term obs sch compat x slot mk B₀ ε

end
end CoulombR12.SeedDetails
