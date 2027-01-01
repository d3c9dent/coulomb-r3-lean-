import CoulombR12.KeplerVolume.Liouville
import CoulombR12.DatedPin.Chart

/-! Relative phase transport, mean velocity, and the initial parent preserve joint volume. -/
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

variable {a₀ T : ℝ} {F : FlowData a₀ T} {D : ℝ → ℝ} {R : Set (PhasePoint × RoughPin)}
    {U : Set DatedPin.Pin}
open CoulombR3.Section3
open TreeVolume (pre)
open Returns.Chart (switch assoc unassoc)
attribute [local irreducible] Density.move

abbrev Sample := PhasePoint × RoughPin

def right (g : ℝ → PhasePoint → PhasePoint) (x : Sample) : Sample :=
  (x.1,x.2.1,g x.2.1 x.2.2)

lemma right_vol {g : ℝ → PhasePoint → PhasePoint}
    (mg : Measurable (uncurry g))
    (h : ∀ t, MeasurePreserving (g t) volume volume) :
    MeasurePreserving (right g) volume volume :=
  (MeasurePreserving.id (volume : Measure PhasePoint)).prod
    ((MeasurePreserving.id (volume : Measure ℝ)).skew_product (g:=g)
      mg (Eventually.of_forall fun t => (h t).map_eq))

def left (g : RoughPin → PhasePoint → PhasePoint) (x : Sample) : Sample :=
  (g x.2 x.1,x.2)

lemma left_vol {g : RoughPin → PhasePoint → PhasePoint}
    (mg : Measurable (uncurry g))
    (h : ∀ t, MeasurePreserving (g t) volume volume) :
    MeasurePreserving (left g) volume volume :=
  Measure.measurePreserving_swap.comp
    (((MeasurePreserving.id (volume : Measure RoughPin)).skew_product (g:=g)
      mg (Eventually.of_forall fun t => (h t).map_eq)).comp Measure.measurePreserving_swap)

def shift (c : ℝ) (p : RoughPin) (x : PhasePoint) : PhasePoint :=
  (x.1,x.2+c • p.2.2)

lemma shift_vol (c : ℝ) : MeasurePreserving (left (shift c)) volume volume := by
  apply left_vol
  · unfold uncurry shift
    fun_prop
  intro p
  exact (MeasurePreserving.id (volume : Measure R3)).prod
    (measurePreserving_add_right volume (c • p.2.2))

def clock (T t : ℝ) := min T (max t 0)
def back (F : FlowData a₀ T) (p : RoughPin) (x : PhasePoint) :=
  F.toDensity.move (clock T p.1) 0 x

lemma back_vol (F : FlowData a₀ T) : MeasurePreserving (left (back F)) volume volume := by
  apply left_vol
  · exact (F.toDensity.move_cont (continuous_const.min
      (continuous_fst.fst.max continuous_const)) continuous_const continuous_snd).measurable
  intro p
  exact F.toDensity.move_preserves ⟨le_min F.origin.2 (le_max_right ..),min_le_left ..⟩ F.origin

def unshear (x : Sample) : Sample := (x.1,pre x.2)

lemma unshear_vol : MeasurePreserving unshear volume volume := by
  have j (s : ℝ) : MeasurePreserving (fun z : PhasePoint => (z.1-min s 0 • z.2,z.2)) volume volume := by
    have y := drift_vol (-min s 0)
    unfold drift at y
    simpa only [neg_smul,sub_eq_add_neg] using y
  exact right_vol (g:=fun s z => (z.1-min s 0 • z.2,z.2))
    (by unfold uncurry; fun_prop) j

attribute [local irreducible] run
lemma iterate_vol (N : ℝ) (d : Measurable D) (m : ℕ) :
    MeasurePreserving (right (fun t => run N (D t) m)) volume volume :=
  right_vol (g:=fun t => run N (D t) m) ((run_meas N m).comp ((d.comp measurable_fst).prodMk measurable_snd))
    (fun t => run_vol N (D t) m)

lemma return_vol (d : Measurable D) :
    MeasurePreserving (right (fun t => drift (-D t))) volume volume :=
  right_vol (by unfold uncurry drift
                exact (measurable_snd.fst.add ((d.comp measurable_fst).neg.smul
                  measurable_snd.snd)).prodMk measurable_snd.snd) (fun _ => drift_vol _)

end
end CoulombR12.KeplerVolume
