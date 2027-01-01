import CoulombR12.MeasuredDetails.Bounds

/-! The density in absolute velocity coordinates, with the displayed displacement and velocity indicators. The formula holds on arbitrary sets. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.TranslationDensity
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 MeasuredDetails
open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section2.Background
open Passages Returns
open KeplerVolume (Sample clock)
open TreeVolume (pre)
open DatedForce (data launch phases arrange)
open Returns.Chart (gap multiplier)
variable {T a t p q Q d N A v C : ℝ} {P : Density T} {H : Force T}
    {K : Set PhasePoint} {o : Bool} {x y u z : R3}

open DatedForce (Visit Speed delay delay_pos divide folded)
open RelativeDate (Test occupancy)
open Returns.Chart (one_extra_dates multiplier_pos multiplier_le)
attribute [local irreducible] Density.move Force.go
variable {D R B τ c U J L δ : ℝ} {n : ℕ} {W : Weights} {μ : Measure PhasePoint}
  {F : FlowData a T}

open OrdinaryCost (nearby)
variable {S : Threshold W (Initial.law F.extended)}

def box (T R C p Q : ℝ) : Set Sample :=
  {X | (‖X.1.1‖ ≤ R ∧ ‖X.1.2‖ ≤ R ∧ ‖X.2.2.2‖ ≤ R) ∧
    X.2.1 ∈ Icc 0 T ∧ ‖X.2.2.1‖ ≤ C*p ∧ ‖X.1.2-X.2.2.2‖ ≤ C*Q}

def density (T R A C p Q : ℝ) :=
  (box T R C p Q).indicator (fun _ => ENNReal.ofReal (A/(p^3*Q)))

theorem measurable_box (T R C p Q : ℝ) : MeasurableSet (box T R C p Q) := by
  let m : Measurable (fun X : Sample => X.2.2.2) := measurable_snd.snd.snd
  exact ((measurableSet_le measurable_fst.fst.norm measurable_const).inter
    ((measurableSet_le measurable_fst.snd.norm measurable_const).inter
      (measurableSet_le m.norm measurable_const))).inter
    ((measurableSet_Icc.preimage measurable_snd.fst).inter
      ((measurableSet_le measurable_snd.snd.fst.norm measurable_const).inter
        (measurableSet_le (measurable_fst.snd.sub m).norm measurable_const)))

theorem measurable_density (T R A C p Q : ℝ) : Measurable (density T R A C p Q) :=
  measurable_const.indicator (measurable_box ..)

theorem apply (T R A C p Q : ℝ) (E : Set Sample) :
    volume.withDensity (density T R A C p Q) E =
      ENNReal.ofReal (A/(p^3*Q)) * volume (E ∩ box T R C p Q) := by
  rw [density,withDensity_indicator (measurable_box ..),withDensity_const,
    smul_apply,smul_eq_mul,Measure.restrict_apply' (measurable_box ..)]

end
end CoulombR12.TranslationDensity
