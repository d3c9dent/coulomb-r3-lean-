import CoulombR12.Projection.Hull

/-! An infinite branch recovers a genuine preimage at almost every point of the hull. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology
namespace CoulombR12.Projection
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open PiNat TopologicalSpace PolishSpace
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Y}
    {f : (ℕ → ℕ) → Y}

variable [TopologicalSpace Y] [OpensMeasurableSpace Y]

omit [OpensMeasurableSpace Y] in
lemma branch {y : Y} (hy : ∀ n x, Step μ f y n x)
    (hy₀ : y ∈ toMeasurable μ (range f)) :
    ∃ x, ∀ n : ℕ, y ∈ closure (f '' cylinder x n) := by
  let A (n : ℕ) := {x : ℕ → ℕ // y ∈ node μ f x n}
  have next : ∀ n (x : A n), ∃ x' : A (n+1), x'.val ∈ cylinder x.val n := by
    intro n x
    obtain ⟨z,hz,h⟩ := (hy n x.val x.property).2
    exact ⟨⟨z,h⟩,hz⟩
  choose g hg using next
  let seq : (n : ℕ) → A n := Nat.rec ⟨fun _ => 0,by simpa [node] using hy₀⟩ g
  have fixed (k n : ℕ) (hk : k+1 ≤ n) : (seq n).val k = (seq (k+1)).val k := by
    induction n, hk using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact (hg j (seq j) k hj).trans ih
  let x : ℕ → ℕ := fun k => (seq (k+1)).val k
  refine ⟨x,fun n => ?_⟩
  have e : cylinder (seq n).val n = cylinder x n :=
    mem_cylinder_iff_eq.mp fun i hi => fixed i n hi
  rw [←e]
  exact (hy _ _ (seq n).property).1

lemma witness [T2Space Y] [IsFiniteMeasure μ] (hf : Continuous f) :
    ∀ᵐ y ∂μ, y ∈ toMeasurable μ (range f) → y ∈ range f := by
  filter_upwards [steps (μ:=μ) (f:=f)] with y hy hy₀
  obtain ⟨x,hx⟩ := branch hy hy₀
  refine ⟨x,?_⟩
  by_contra ne
  obtain ⟨u,v,hu,hv,hxu,hyv,dis⟩ := t2_separation ne
  let : MetricSpace (ℕ → ℕ) := metricSpaceNatNat
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (hf.continuousAt.preimage_mem_nhds (hu.mem_nhds hxu))
  obtain ⟨n,hn⟩ : ∃ n : ℕ, (1/2 : ℝ)^n < r :=
    exists_pow_lt_of_lt_one hr (by norm_num)
  obtain ⟨_,hz,⟨z,hz',rfl⟩⟩ := _root_.mem_closure_iff.mp (hx n) v hv hyv
  exact disjoint_left.mp dis (sub ((mem_cylinder_iff_dist_le.mp hz').trans_lt hn)) hz

end
end CoulombR12.Projection
