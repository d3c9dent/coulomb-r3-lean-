import CoulombR12.ScatteringPin.Integral

/-! Domination on arbitrary observed sets, for either choice of time direction. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ScatteringPin
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3
open scoped Interval
open DatedPin (Pin)
open KeplerVolume (Sample clock output unshear unshear_vol left shift shift_vol)
open TreeVolume (pre)
open Returns.Chart (assoc unassoc)
open ScatteringLaw (jump kernel)
variable {a T t N H q p R C c A M D : ℝ} {F : FlowData a T}
  {Y : Set Sample} {U : Set Pin} {k : Bool}
attribute [local irreducible] Density.move

structure Captured (F : FlowData a T) (R N : ℝ) (k : Bool) (U : Set Pin)
    (x : Sample) : Prop where
  separated : (pre x.2).2.1 ≠ 0
  size : ‖(pre x.2).2.1‖ ≤ R
  test : event F N k x ∈ U

/-- Outer measures suffice, so any further restrictions on admitting histories
can be kept. The original absolute time survives the map. -/
theorem volume_side (hn : 0 < N)
    (g : ∀ x ∈ Y, Captured F R N k U x) :
    volume Y ≤ volume (closedBall (0:R3) R) * volume U := by
  let V := toMeasurable volume U
  let f : Pin → ℝ≥0∞ := V.indicator (fun _ => 1)
  have mv : MeasurableSet V := measurableSet_toMeasurable ..
  have m : Measurable f := measurable_const.indicator mv
  have v : (∫⁻ w, f w) = volume U := by
    rw [show f = V.indicator (fun _ => 1) from rfl,lintegral_indicator_const mv,one_mul,
      show volume V = volume U from measure_toMeasurable ..]
  let b (x : XT × PhasePoint) := kernel R (fun _ => 1) x.2 * f (read F N k x)
  have d : Measurable b :=
    ((ScatteringLaw.kernel_meas measurable_const R).comp measurable_snd).mul
      (m.comp (read_meas F hn k))
  have e : Y ⊆ coordinates ⁻¹' {z | 1 ≤ b z} := by
    intro x hx
    have p := g x hx
    have w : event F N k x ∈ V := subset_toMeasurable _ _ p.test
    change 1 ≤ kernel R (fun _ => 1) (pre x.2).2 * f (event F N k x)
    rw [kernel,ite_eq_left ⟨p.separated,p.size⟩,show f (event F N k x) = 1 from indicator_of_mem w _,
      one_mul]
  refine ((measure_mono e).trans (coordinates_vol.measure_preimage_le _)).trans ?_
  have y : MeasurableSet {z | 1 ≤ b z} := measurableSet_le measurable_const d
  rw [←lintegral_indicator_one y,←v]
  refine (lintegral_mono ?_).trans (phase_integral F R hn k m)
  exact indicator_le fun z h => h

theorem volume_both (hn : 0 < N)
    (g : ∀ x ∈ Y, ∃ k, Captured F R N k U x) :
    volume Y ≤ 2*(volume (closedBall (0:R3) R) * volume U) := by
  let V (k : Bool) := {x | Captured F R N k U x}
  have sub : Y ⊆ V false ∪ V true := by
    intro x hx
    obtain ⟨k,v⟩ := g x hx
    cases k
    · exact Or.inl v
    exact Or.inr v
  have l (k : Bool) : volume (V k) ≤ _ := volume_side hn
    (F:=F) (R:=R) (k:=k) (U:=U) (Y:=V k) (fun _ h => h)
  rw [two_mul]
  exact (measure_mono sub).trans ((measure_union_le ..).trans (add_le_add (l false) (l true)))

end
end CoulombR12.ScatteringPin
