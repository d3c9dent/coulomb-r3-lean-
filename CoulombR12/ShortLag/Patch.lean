import CoulombR3.Section3.LagTheorem
import CoulombR12.ShortTwo.Hits

/-! The triangular transformation uses only phase-volume preservation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ShortLag
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Lag
open VelocityTest hiding slice
open TreeVolume hiding slice
open scoped ContDiff Interval
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {s d : Finset V} {i j k l x y z u v : V}
    {X : Type} [MeasurableSpace X] {μ : V → Measure X} [∀ i, SigmaFinite (μ i)]
    {a b t r R C Q D m U W : ℝ} {K M : ℝ≥0∞} {n : ℕ}
    {B : ExtendedBackground} {L : RoughSpatialField}

open Kick
variable {c : Circuit V} {p q τ : V → ℝ} {P P' : V → PhasePoint}
    {Z Z' : PhasePoint} {F : V → V} {u₀ v₀ x₀ : R3}

variable (g : Scales C p q) (hr : 0 ≤ R) (ok : ∀ i, τ i ∈ Kick.span B)
    (d₁ : 0 < gap c τ i)

lemma diff_mp (data : ShortTwo.Preserves B L) (h : Branches F s) (τ : V → ℝ) :
    MeasurePreserving (patch (diff B L F τ) s) volume volume ∧
    Injective (patch (diff B L F τ) s) := by
  have ne (i : V) (hi : i ∈ s) : F i ≠ i := by
    obtain ⟨j,m,h⟩ := h {i} (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty _)
    obtain rfl := Finset.mem_singleton.mp m
    simpa using h
  apply triangular (μ:=fun _ => volume) _ h
  · intro i _ p q a b; rw [diff,diff,a,b]
  · intro i hi p
    simp only [diff,update_self,update_of_ne (ne i hi)]
    exact (shift_mp (move B L (τ i) (p (F i)))).comp
      (data (τ i))
  · intro i hi p q e u
    unfold diff at u
    rw [e] at u
    exact move_inj _ _ _ (sub_left_inj.mp u)
  apply Measurable.of_eval
  intro i
  exact ((data _).measurable.comp (measurable_pi_apply i)).sub
    ((data _).measurable.comp (measurable_pi_apply _))

lemma pack_mp (data : ShortTwo.Preserves B L) (c : Circuit V) (τ : V → ℝ) (i : V) :
    MeasurePreserving (pack B L c τ i) volume volume ∧
    Injective (pack B L c τ i) :=
  diff_mp data (c.chain i) τ

lemma slice_mp (i : V) (data : ShortTwo.Preserves B L) :
    MeasurableSet (slice B L c C R p q τ i) ∧
    volume (touch B L c C R p q τ) = volume (slice B L c C R p q τ i) := by
  obtain ⟨mp,inj⟩ := pack_mp data c τ i
  have h : MeasurableSet (slice B L c C R p q τ i) :=
    (mp.measurable.measurableEmbedding inj).measurableSet_image.mpr touch_m
  exact ⟨h,by rw [←mp.measure_preimage h.nullMeasurableSet,Lag.slice,preimage_image_eq _ inj]⟩

end
end CoulombR12.ShortLag
