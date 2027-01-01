import CoulombR12.PlainTest.High
import CoulombR12.Returns.Elastic

/-! At a nonnegative date keep the outgoing absolute velocities and the common launch position as coordinates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ElasticVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Background
open TreeVolume (pre)
open KeplerVolume (Sample before before_vol left right shift drift return_vol shift_vol group group_vol
  unshear state tendsto_run transfer clock)
open Returns (Seed Threshold Weights)
open DatedPin (Pin)
variable {a T s t N p r d R q τ h α M : ℝ} {n : ℕ}
    {F : FlowData a T} {D : ℝ → ℝ} {Y : Set Sample} {U : Set Seed} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
attribute [local irreducible] Density.move KeplerVolume.run

def launch (x : Pin) : Seed := ((x.2.1,x.1.1),x.1.2,x.2.2+x.1.2)

theorem launch_vol : MeasurePreserving launch volume volume := by
  have h : MeasurePreserving (fun x : R3 × R3 => (x.1,x.2+x.1)) volume volume :=
    (MeasurePreserving.id (volume : Measure R3)).skew_product (g:=fun y x => x+y)
      (measurable_snd.add measurable_fst)
      (Eventually.of_forall fun y => (measurePreserving_add_right volume y).map_eq)
  exact (Measure.measurePreserving_swap.prod h).comp (Returns.Chart.shuffle R3 R3 ℝ R3)

def afterCore (D : ℝ → ℝ) :=
  Prod.map (id : R3 → R3) launch ∘ group ∘ left (shift (-(1/2))) ∘ right (fun t => drift (-D t))

lemma after_vol (d : Measurable D) :
    MeasurePreserving (afterCore D) volume volume :=
  ((MeasurePreserving.id (volume : Measure R3)).prod launch_vol).comp
    (group_vol.comp ((shift_vol (-(1/2))).comp (return_vol d)))

def output (x : Sample) (v : R3) : Seed :=
  launch ((x.1.1,x.1.2+(1/2:ℝ) • x.2.2.2+(-(1/2:ℝ)) • v),x.2.1,v)

def Admits (N : ℝ) (D : ℝ → ℝ) (r : ℝ) (U : Set Seed) (x : Sample) :=
  let s := x.2.1
  let t := s + D x.2.1
  ∃ K : KeplerSolution, K.N = N ∧ s ∈ Icc 0 K.T ∧ t ∈ Icc 0 K.T ∧
    state K s = (pre x.2).2 ∧ ‖K.z t - D x.2.1 • K.v t‖ ≤ r ∧
    output x (K.v t) ∈ U

end
end CoulombR12.ElasticVolume
