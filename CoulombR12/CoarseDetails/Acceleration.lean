import CoulombR12.Primitive.Fees

/-! The physical derivative at every interior time of the admitted prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CoarseDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section2.Background
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
open Returns Probe Exceptional Passages Monitor Sync Passages.Angles Route
open Primitive PinMoment
variable {n : ℕ} {a T D R C L N t s K M : ℝ} {F : FlowData a T}
  {B : GroupSystem n} {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}
  {i : Fin n} {V : Type u} [Fintype V] [DecidableEq V]
  {p : V → RoughPin} {b : Frame V a T} {σ : V → Fin n}
  {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
  {g : ℝ → R3} {d : ℝ}
set_option synthInstance.maxSize 8192
attribute [local irreducible] Density.move Force.go

def forceSum (B : GroupSystem n) (i : Fin n) (r : ℝ) :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), bulkPairForce B i j r

include h in
lemma continuous (i : Fin n) : ContinuousOn (forceSum B i) (Icc 0 B.t₁) := by
  apply continuousOn_finsetSum
  intro j hj
  exact continuousOn_bulkPairForce h.orbit (Finset.mem_filter.mp hj).2.symm

include h in
theorem acceleration (i : Fin n) (ht : t ∈ Ioo 0 B.t₁) :
    HasDerivAt (B.v i) (forceSum B i t) t := by
  have c := continuous h i
  have z := c.intervalIntegrable_of_Icc (μ:=volume) h.pos.le
  have m : IntervalIntegrable (forceSum B i) volume 0 t :=
    z.mono_set ((uIcc_subset_Icc (left_mem_Icc.mpr h.pos.le)
      (Ioo_subset_Icc_self ht)).trans Icc_subset_uIcc)
  have d := intervalIntegral.integral_hasDerivAt_right m
    (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem z.1.aestronglyMeasurable
      (Ioc_mem_nhds ht.1 ht.2)) (c.continuousAt (Icc_mem_nhds ht.1 ht.2))
  refine (d.add_const (B.v i 0)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with y m
  exact sub_eq_iff_eq_add.mp (physical_v_sub_eq h.orbit i (left_mem_Icc.mpr h.pos.le) m)

end
end CoulombR12.CoarseDetails
