import CoulombR12.Projection.Image
import Mathlib.MeasureTheory.Measure.Prod

/-! Averaging over an auxiliary phase without a measurable choice of histories. -/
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

variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace Z] {g : X → Y} {s : Set X}
    {K : Set (X × Z)} {b : ℝ≥0∞}

/-- First average inside the original history. Afterwards every point of
the set used in the upper bound has an actual history and an actual shift. -/
theorem average (μ : Measure Y) (ν : Measure Z) [SFinite μ] [SFinite ν]
    (m : MeasurableSet s) (mg : Measurable g) (mk : MeasurableSet K)
    (h : ∀ x ∈ s, b ≤ ν (Prod.mk x ⁻¹' K)) :
    ∃ t U, Hull μ (g '' s) t ∧ MeasurableSet U ∧
      (∀ z y, (z,y) ∈ U → ∃ x ∈ s, g x = y ∧ (x,z) ∈ K) ∧
      b * μ t ≤ ν.prod μ U := by
  obtain ⟨t,ht⟩ := project μ m mg
  let swap : X × Z → Z × Y := fun p => (p.2,g p.1)
  have ms : Measurable swap := measurable_snd.prodMk (mg.comp measurable_fst)
  obtain ⟨v,hv⟩ := project (ν.prod μ) (mk.inter (measurable_fst m)) ms
  obtain ⟨U,mU,u,e⟩ := hv.core
  refine ⟨t,U,ht,mU,?_,?_⟩
  · intro z y k
    obtain ⟨⟨x,z'⟩,⟨h,hx⟩,he⟩ := u k
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (z',g x) = (z,y) from he)
    exact ⟨x,hx,rfl,h⟩
  rw [←e,Measure.prod_apply_symm hv.meas,←lintegral_indicator_const ht.meas]
  apply lintegral_mono_ae
  filter_upwards [ht.real] with y hy
  by_cases yt : y ∈ t
  · rw [indicator_of_mem yt]
    obtain ⟨x,hx,rfl⟩ := hy yt
    exact (h x hx).trans (measure_mono fun z hz => hv.sub ⟨(x,z),⟨hz,hx⟩,rfl⟩)
  rw [indicator_of_notMem yt]
  exact bot_le

end
end CoulombR12.Projection
