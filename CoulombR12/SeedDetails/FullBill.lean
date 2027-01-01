import CoulombR12.SeedDetails.Inserted

/-! Reinsert the entire omitted-clock mass and the original rank tilt before the exterior estimate. -/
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
lemma full_bill (x : X₀) :
    ENNReal.ofReal (Seeds.bill w F.base A (labels obs.hn (obs.hc x)) (graphOf a₀) H) *
        (∏ e ∈ omitted a₀.q, clocks w F.base A M a₀ obs.hn (obs.hc x) e univ) =
      (40:ℝ≥0∞)^H.edgeSet.ncard * power n (w.α*extra a₀) * factor obs a₀ x := by
  let l := labels obs.hn (obs.hc x)
  let t := (obs.paths x).t₁
  have nn (e) : 0 ≤ sums F.base A l t e :=
    ((sch x).setup.total_pos F.base A (l e) ⟨(sch x).date.le,le_rfl⟩).le
  have u : (∏ e ∈ omitted a₀.q, clocks w F.base A M a₀ obs.hn (obs.hc x) e univ) =
      ENNReal.ofReal (∏ e ∈ omitted a₀.q, sums F.base A l t e) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun e _ => nn e)]
    exact Finset.prod_congr rfl fun e _ => Chords.clock_total (sch x) (l e) _
  have b : 0 ≤ Seeds.bill w F.base A l (graphOf a₀) H := Seeds.bill_nn (sch x)
  have np : 0 ≤ (n:ℝ) := by positivity
  have p : 0 ≤ (40:ℝ)^H.edgeSet.ncard * (n:ℝ)^(w.α*extra a₀) := by positivity
  dsimp only [factor]
  rw [u,←ENNReal.ofReal_mul b,←ENNReal.ofReal_ofNat (n:=40),←ENNReal.ofReal_pow (by norm_num),
    power,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul p]
  congr 1
  unfold l t
  unfold Seeds.bill Pins.retainedCost Pins.outerWeight
  rw [(compat x).rank,Seeds.slope,tilt29,Nat.cast_add,add_sub_cancel_left]
  ring

end
end CoulombR12.SeedDetails
