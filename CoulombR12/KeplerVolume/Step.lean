import CoulombR3.Section1.ProbeProof
import CoulombR3.Section2.PulseMain
import CoulombR12.Returns.Chart

/-! Each signed drift and force update is a triangular translation preserving full phase volume. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.KeplerVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {x y : R3} {z w : PhasePoint} {K : KeplerSolution}
  {N h ρ ε η δ s t a b r M C : ℝ} {i m : ℕ} {E : Set PhasePoint}

def accel (N : ℝ) (x : R3) : R3 := (2/N) • coulombK x

def kick (N h : ℝ) (w : PhasePoint) : PhasePoint := (w.1,w.2+h • accel N w.1)
def drift (h : ℝ) (w : PhasePoint) : PhasePoint := (w.1+h • w.2,w.2)
def step (N h : ℝ) := drift h ∘ kick N h

def run (N t : ℝ) (m : ℕ) := (step N (t/m))^[m]

lemma accel_meas (N : ℝ) : Measurable (accel N) :=
  (measurable_const (a:=2/N)).smul measurable_coulombK

lemma skew {f : R3 → R3} (mf : Measurable f) :
    MeasurePreserving (fun w : PhasePoint => (w.1,w.2+f w.1)) volume volume :=
  (MeasurePreserving.id (volume : Measure R3)).skew_product (g:=fun x u => u+f x)
    (measurable_snd.add (mf.comp measurable_fst))
    (Eventually.of_forall fun x => (measurePreserving_add_right volume (f x)).map_eq)

lemma kick_vol (N h : ℝ) : MeasurePreserving (kick N h) volume volume :=
  skew ((measurable_const (a:=h)).smul (accel_meas N))

lemma drift_vol (h : ℝ) : MeasurePreserving (drift h) volume volume :=
  Measure.measurePreserving_swap.comp
    ((skew (f:=fun y => h • y) ((measurable_const (a:=h)).smul measurable_id)).comp
      Measure.measurePreserving_swap)

lemma step_vol (N h : ℝ) : MeasurePreserving (step N h) volume volume :=
  (drift_vol h).comp (kick_vol N h)

lemma run_vol (N t : ℝ) (m : ℕ) : MeasurePreserving (run N t m) volume volume :=
  (step_vol N _).iterate _

lemma run_meas (N : ℝ) (m : ℕ) : Measurable (fun a : ℝ × PhasePoint => run N a.1 m a.2) := by
  have h (i : ℕ) : Measurable (fun a : ℝ × PhasePoint => (step N (a.1/m))^[i] a.2) := by
    induction i with
    | zero => exact measurable_snd
    | succ i hi =>
      simp only [iterate_succ_apply',step,Function.comp_apply,drift,kick]
      have u : Measurable (fun a : ℝ × PhasePoint => a.1 / (m:ℝ)) :=
        measurable_fst.div_const _
      have y := hi.snd.add (u.smul ((accel_meas N).comp hi.fst))
      exact (hi.fst.add (u.smul y)).prodMk y
  exact h m

end
end CoulombR12.KeplerVolume
