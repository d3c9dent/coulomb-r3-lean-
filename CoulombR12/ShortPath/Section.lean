import CoulombR12.ShortBranch.Diameter
import CoulombR3.Section3.LagSlice

/-! A product slice in either translation coordinate. The untouched coordinates retain their exact volumes. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ShortPath
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleLocal (orbit orbit_eq zero_mem extInt run)
open CycleVisit (coast gain gp travel travel_bound)
open Returns (Force)
attribute [local irreducible] Force.go Density.move
variable {a T s t r d L C M p q D Q u v H E J B : ℝ} {n m : ℕ}
  {F : FlowData a T} {x y z w x₁ y₁ x₂ y₂ : PhasePoint} {I J₁ : R3}
open ShortFlow (width Step Room Sizes rate along factor side charge)
variable {V : Type} {i j : V} {l r₀ : List V} {b : Bool}
  {τ P U : V → ℝ} {Z Z' Y Y' : V → PhasePoint}
open ShortBranch (Arms Band endGap trueGap rectangle chart)
open Spread (atom)
variable {a₀ : Arms V} {A₀ A₁ : Set (V → PhasePoint)} {E₀ : Set PhasePoint} {S : ℝ}

lemma turn_volume : MeasurePreserving (@Prod.swap R3 R3) volume volume := by
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap

lemma section_bound (m : MeasurableSet E₀) (cp : 0 < C) (sp : 0 < S)
    (pp : 0 < p) (qp : 0 < q) (inside : E₀ ⊆ box (C*p) (C*q))
    (lo : ∀ z ∈ E₀, ∀ w ∈ E₀, ∀ I, z-w = along b I → ‖I‖ ≤ S*side b p q) :
    volume E₀ ≤ ENNReal.ofReal ((S/C)^3) * volume (box (C*p) (C*q)) := by
  rw [box_eq (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
  cases b
  · rw [←turn_volume.measure_preimage m.nullMeasurableSet]
    refine (Lag.sphere (x₀:=0) (m.preimage turn_volume.measurable)
      (show 0 ≤ C*q by positivity) (show 0 ≤ S*p by positivity) ?_ ?_).trans_eq ?_
    · intro z h
      rw [sub_zero]
      exact (box_mem.mp (inside h)).2
    · intro x v w y y'
      exact lo _ y _ y' (v-w) (by simp [along,Prod.mk_sub_mk])
    congr 1
    unfold content
    field_simp
  refine (Lag.sphere (x₀:=0) m
    (show 0 ≤ C*p by positivity) (show 0 ≤ S*q by positivity) ?_ ?_).trans_eq ?_
  · intro z h
    rw [sub_zero]
    exact (box_mem.mp (inside h)).1
  · intro x v w y y'
    exact lo _ y _ y' (v-w) (by simp [along,Prod.mk_sub_mk])
  congr 1
  unfold content
  field_simp

variable [Fintype V] [DecidableEq V]

lemma sliced (mE : MeasurableSet A₀) (sub : A₀ ⊆ rectangle C P U) (i : V)
    (cost : ∀ Y, volume ((fun z => update Y i z) ⁻¹' A₀) ≤
      ENNReal.ofReal S * volume (box (C*P i) (C*U i))) :
    volume A₀ ≤ ENNReal.ofReal S * volume (rectangle C P U) := by
  have m := ShortBranch.rect_m C P U
  rw [←lintegral_indicator_one mE,←lintegral_indicator_one m,←lintegral_const_mul _
    (measurable_one.indicator m)]
  apply lintegral_le_of_lmarginal_le (μ:=fun _ : V => volume) {i}
    (measurable_one.indicator mE) ((measurable_one.indicator m).const_mul _)
  rw [lmarginal_singleton,lmarginal_singleton]
  intro Y
  let J := fun z => update Y i z
  have mj : Measurable J := measurable_update Y
  change (∫⁻ z, (J ⁻¹' A₀).indicator 1 z) ≤ ∫⁻ z, ENNReal.ofReal S *
    (J ⁻¹' rectangle C P U).indicator 1 z
  rw [lintegral_indicator_one (mE.preimage mj),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator_one (m.preimage mj)]
  rcases (J ⁻¹' A₀).eq_empty_or_nonempty with emp|⟨z,hz⟩
  · rw [emp,measure_empty];exact bot_le
  refine (cost Y).trans (mul_le_mul' le_rfl (measure_mono ?_))
  intro z' a j _
  change update Y i z' j ∈ _
  rcases eq_or_ne j i with rfl|n
  · rw [update_self];exact a
  rw [update_of_ne n]
  simpa only [J,update_of_ne n] using sub hz j (mem_univ _)

end
end CoulombR12.ShortPath
