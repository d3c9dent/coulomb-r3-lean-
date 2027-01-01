import CoulombR12.Interior.Mass

/-! Exact six dimensional ball ratio, including the residual diameter power. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Interior
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Coordinates.Replay
open PinMoment (edge common pin)
open Passages.Angles (Calibration)
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out Orientation Away Related Fits
  datum truth cell_near buffer)
open Restoration (err distE dy dw activeTime)
open Successive (Down Priority part sectionTree Kept Proper)
open Volume (paired tagged Realizes)
open SimpleGraph (edgeSet_mono Adj Reachable Walk isBridge_iff isAcyclic_iff_forall_adj_isBridge
  deleteEdges_adj)
variable {n k b i : ℕ} {a σ D Z d M C₀ ε β v : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {Λ : Finset ℝ} {F : FlowData a σ} {cal : Calibration F.base}
    {H : Full n} {o : Bool} {a₀ : Specification.Route w H} {x y z root : H.verts}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {V W : Set H.verts} {q : Branch H} {α : Orientation q}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {j : Ed a₀.q} {J₁ : Set PhasePoint} {L : Volume.Shell a₀.q}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
attribute [local instance high] Replay.liveEq

open FirstEquality (power power_plus power_le)
open Unforced (gain)

def overhead (A : Graph.Settings) (v : ℝ) := 6*(2*Cuts.exponent A + v)

lemma size_pow {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) :
    size (r*u) = size r * ENNReal.ofReal (u^6) := by
  unfold size
  rw [show (0:PhasePoint) = ((0:R3),(0:R3)) from rfl,←closedBall_prod_same,
    ←closedBall_prod_same,Measure.volume_eq_prod R3 R3,Measure.prod_prod,Measure.prod_prod,
    TreeVolume.ball_vol _ (mul_nonneg hr hu),TreeVolume.ball_vol _ hr]
  rw [show unitBallVolumeR3 * (r*u)^3 = unitBallVolumeR3 * r^3 * u^3 by ring,
    ENNReal.ofReal_mul' (by positivity : 0 ≤ u^3),
    show u^6 = u^3 * u^3 by ring, ENNReal.ofReal_mul (by positivity : 0 ≤ u^3)]
  ring

lemma normalize (np : 0 < (n:ℝ)) :
    size (Cuts.diameter A n v 1) = size (boxScaleP0 n v) * power n (overhead A v) := by
  have t : Cuts.diameter A n v 1 = boxScaleP0 n v * (n:ℝ)^(2*Cuts.exponent A + v) := by
    unfold Cuts.diameter Marks.wide Passages.radius boxScaleP0
    rw [Real.sqrt_one,div_one,Real.rpow_neg np.le,←Real.sqrt_eq_rpow,
      mul_assoc,←Real.rpow_add np,show 3*v+(2*Cuts.exponent A+v) = 2*Cuts.exponent A+4*v by ring]
  rw [t,size_pow (boxScaleP0_pos np).le (by positivity),power,overhead,
    mul_comm 6,Real.rpow_mul np.le,Real.rpow_ofNat]

lemma small (h : A.ψ ≤ 0.00000000001) (d : v ≤ 0.00000000001) :
    overhead A v ≤ Unforced.gain / 4 := by
  unfold overhead Cuts.exponent Unforced.gain
  linarith

lemma launch_radius (nn : 1 ≤ (n:ℝ)) (d : v ≤ 0.00000000001) :
    boxScaleP0 n v ≤ Restoration.R Flight.precision n := by
  rw [boxScaleP0,←Real.rpow_add (zero_lt_one.trans_le nn)]
  apply Real.rpow_le_rpow_of_exponent_le nn
  unfold Flight.precision
  linarith

end
end CoulombR12.Interior
