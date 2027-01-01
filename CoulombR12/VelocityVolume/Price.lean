import CoulombR12.VelocityVolume.Project
import CoulombR12.VelocityPath.Wide

/-! The radius, grid width and logarithmic factor are paid from the exponent gap h minus rho. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.VelocityVolume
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

open Interior
open Measured (Data Ready anchor times points)
open Seeds (internal graphOf)
open Restoration (linkAt no_repeat)
variable {r C : ℝ} {l : ℕ}
open scoped CoulombR12.Volume
open Volume (laws)
open FirstEquality (power power_plus power_le)
open Seeds (Inner read)
open VelocityPath (Smooth Last factor)
variable {p : PhasePoint} {g g' : Ed a₀.q → RoughPin} {z₁ z₂ : PhasePoint}
    {J₀ : ℕ} {R Y : ℝ≥0∞} {ρ θ h : ℝ}
    (r₀ : Ready F w cal A Λ d M ε D Z v C₀ k b n J₁) (pr : Proper a₀.q.order)
    (cut : a₀.cut = none) (width : 2 ≤ C₀)
    (hx : x ∈ a₀.J.verts) (hy : y ∈ a₀.J.verts) (last : Last a₀ x y z j l)
    (small : boxScaleP0 n v ≤ r) (off : marks a₀ = ∅)


open VelocityTest (radExp)
open VelocityPath (radiusAt)
def fixed (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (l : ℕ) :=
  ENNReal.ofReal (Volume.constant w F.base A) * ENNReal.ofReal (σ - -A.Tbar) *
    ENNReal.ofReal (257 * unitBallVolumeR3 * (factor F w l)^2) * area F w

lemma finite (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (l : ℕ) :
    fixed F w A l ≠ ⊤ := by
  unfold fixed area Interior.size
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) measure_closedBall_lt_top.ne

def ReadyFee (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (l : ℕ)
    (θ : ℝ) (n : ℕ) :=
  fixed F w A l * ENNReal.ofReal (Real.log n ^ 3) ≤ power n θ

theorem readyFee (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (l : ℕ)
    (hp : 0 < θ) : ∀ᶠ n in atTop, ReadyFee F w A l θ n := by
  filter_upwards [Seeds.logarithm hp (ENNReal.toReal_nonneg (a:=fixed F w A l)) 3] with n p
  rwa [Seeds.choices,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (finite F w A l)] at p

lemma bill_eq (np : 0 < (n:ℝ)) :
    bill F w A l n (radiusAt n C ρ θ) * area F w =
      fixed F w A l * ENNReal.ofReal (Real.log n ^ 3) *
        power n ((radExp C ρ+θ)*((2:ℕ):ℝ)) := by
  have a : 0 ≤ Volume.constant w F.base A := zero_le_one.trans (le_max_left ..)
  rw [bill,charge,ENNReal.ofReal_mul a, mul_pow,←mul_assoc (257 * unitBallVolumeR3),
    ENNReal.ofReal_mul (by positivity [unitBallVolumeR3_nonneg]),
    FirstEquality.power_times,power,←ENNReal.ofReal_pow (Real.rpow_nonneg np.le _)]
  unfold fixed radiusAt
  ring

def Margin (w : Coordinates.Range) (A : Graph.Settings) (θ v ρ h : ℝ) :=
  Binned.extra w + overhead A v + 14*θ + 24*v*w.g + ρ ≤ h

def price (w : Coordinates.Range) (C h θ : ℝ) (n : ℕ) :=
  power n (Binned.extra w - (C-θ+h))

theorem pay (nn : 1 ≤ (n:ℝ)) (vp : 0 ≤ v) (p : Margin w A θ v ρ h)
    (cost : ReadyFee F w A l θ n) :
    price w C h θ n * (power n (overhead A v) *
      (bill F w A l n (radiusAt n C ρ θ) * area F w)) ≤ Seeds.target θ v a₀ := by
  have bound : (Specification.insideCost a₀.q a₀.J:ℝ) ≤ 2*w.g := by
    exact_mod_cast VelocityTest.inside_le a₀
  have np := zero_lt_one.trans_le nn
  rw [bill_eq np]
  refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul_left cost _) _) _).trans ?_
  rw [price,←power_plus np,←power_plus np,←power_plus np,Seeds.target]
  apply power_le nn
  unfold radExp
  push_cast
  unfold Margin at p
  linarith only [p,mul_le_mul_of_nonneg_left bound vp]

end
end CoulombR12.VelocityVolume
