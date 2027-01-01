import CoulombR12.ScatteringPin.Dated
import CoulombR12.ScatteringLaw.Density

/-! Integration against arbitrary nonnegative functions of the parent phase, date and scattering velocity. -/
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

abbrev XT := PhasePoint × ℝ

def coordinates (x : Sample) : XT × PhasePoint :=
  (((stage x).1,(stage x).2.1),(stage x).2.2)

theorem coordinates_vol : MeasurePreserving coordinates volume volume :=
  (unassoc PhasePoint ℝ PhasePoint).comp stage_vol

def chart (F : FlowData a T) (x : XT × R3) : Pin := launch F (x.1.1,x.1.2,x.2)

theorem chart_vol (F : FlowData a T) : MeasurePreserving (chart F) volume volume :=
  (launch_vol F).comp (assoc PhasePoint ℝ R3)

def read (F : FlowData a T) (N : ℝ) (k : Bool) (x : XT × PhasePoint) :=
  chart F (x.1,jump N k x.2)

lemma read_meas (F : FlowData a T) (hn : 0 < N) (k : Bool) :
    Measurable (read F N k) :=
  (chart_vol F).measurable.comp
    (measurable_fst.prodMk ((ScatteringLaw.jump_meas hn k).comp measurable_snd))

theorem phase_integral (F : FlowData a T) (R : ℝ) (hn : 0 < N) (k : Bool)
    {f : Pin → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ x : XT × PhasePoint, kernel R (fun _ => 1) x.2 * f (read F N k x)) ≤
      volume (closedBall (0:R3) R) * ∫⁻ w, f w := by
  have l := (ScatteringLaw.kernel_meas (a:=fun _ => 1) measurable_const R).comp
    (show Measurable (@Prod.snd XT PhasePoint) from measurable_snd)
  have i := m.comp (read_meas F hn k)
  have j := m.comp (chart_vol F).measurable
  have b : Measurable (fun x : XT × PhasePoint =>
      kernel R (fun _ => 1) x.2 * f (read F N k x)) := l.mul i
  have d : Measurable (fun x : XT × R3 => f (chart F x)) := j
  have u : Measurable (fun x : XT => ∫⁻ y : R3, f (chart F (x,y))) := d.lintegral_prod_right'
  rw [← (chart_vol F).lintegral_comp m,Measure.volume_eq_prod XT PhasePoint,
    Measure.volume_eq_prod XT R3,lintegral_prod _ b.aemeasurable,
    lintegral_prod _ d.aemeasurable,←lintegral_const_mul _ u]
  apply lintegral_mono
  intro w
  exact ScatteringLaw.push R hn k (f:=fun x => f (chart F (w,x)))
    (j.comp ((measurable_const (a:=w)).prodMk measurable_id))

end
end CoulombR12.ScatteringPin
