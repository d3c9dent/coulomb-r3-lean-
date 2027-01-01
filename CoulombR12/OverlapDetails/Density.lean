import CoulombR12.CubeDetails.Square

/-! The pushforward velocity measure convolved with the normalized indicator of the terminal ball. Joint measurability includes the date parameters. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OverlapDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR3.Section2.Background
open CoulombR12.Returns CoulombR12.Returns.Overlap
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {x y : R3} {T p R d c k a b r s t : ℝ} {W : Weights} {P : Density T}

variable (F G : Family X) (R p : ℝ)

def doubleVolume (p : ℝ) := (2*p)^3 * unitBallVolumeR3

lemma positive (hp : 0 < p) : 0 < doubleVolume p :=
  mul_pos (by positivity) unit_pos

theorem normalized (hp : 0 < p) (y : R3) :
    doubleVolume p = volume.real (ball y (2*p)) := by
  rw [volume_real_ball_R3 _ (by positivity : 0 ≤ 2*p)]
  rfl

def amount (a : X × R3) := load (F.atParam a.1) R p a.2

def smoothDensity (a : X × R3) := amount F R p a / doubleVolume p

def terminalLaw (q : X) :=
  ((velocities R).restrict (F.atParam q).domain).map (F.atParam q).target

theorem push (q : X) (y : R3) :
    amount F R p (q,y) = (terminalLaw F R q).real (ball y (2*p)) := by
  rw [terminalLaw,measureReal_def,Measure.map_apply (F.atParam q).map measurableSet_ball,
    Measure.restrict_apply (measurableSet_ball.preimage (F.atParam q).map),inter_comm]
  apply congrArg ENNReal.toReal
  apply congrArg (velocities R)
  ext v
  simp only [window,mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_ball]
  rw [dist_comm y]

theorem convolution (hp : 0 < p) (q : X) (y : R3) :
    smoothDensity F R p (q,y) =
      ∫ z, (ball (0:R3) (2*p)).indicator (fun _ => (volume.real (ball (0:R3) (2*p)))⁻¹)
        (y-z) ∂terminalLaw F R q := by
  have eq : (fun z => (ball (0:R3) (2*p)).indicator
      (fun _ => (volume.real (ball (0:R3) (2*p)))⁻¹) (y-z)) =
      (ball y (2*p)).indicator (fun _ => (doubleVolume p)⁻¹) := by
    rw [normalized p hp (0:R3)]
    funext z
    simp only [indicator,mem_ball,dist_zero_right,←dist_eq_norm,dist_comm y z]
  rw [smoothDensity,push,eq,integral_indicator_const _ measurableSet_ball,smul_eq_mul,
    div_eq_mul_inv]

theorem amount_m : Measurable (amount F R p) := by
  let U : Set ((X × R3) × R3) :=
    {a | (a.1.1,a.2) ∈ F.domain ∧ dist a.1.2 (F.target (a.1.1,a.2)) < 2*p}
  have m : Measurable (fun a : (X × R3) × R3 => (a.1.1,a.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have h : MeasurableSet U := (F.measurable.preimage m).inter
    (measurableSet_lt (measurable_fst.snd.dist (F.map.comp m)) measurable_const)
  exact fibre_meas (velocities R) h

theorem smooth_m : Measurable (smoothDensity F R p) := (amount_m F R p).div_const _

end
end CoulombR12.OverlapDetails
