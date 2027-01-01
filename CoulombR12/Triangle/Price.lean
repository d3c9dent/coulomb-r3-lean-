import CoulombR12.FineGate.Fast
import CoulombR12.Triangle.Bulk
import CoulombR12.RepeatMeasure.Rate

/-! The two possible charges for a triangle, measured under the time-velocity launch law. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Triangle
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
open Comparison (monitor Check Represents Grouped region)
open LaunchTest (fine tolerance)
attribute [local irreducible] Density.move
variable {n k m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ}
    {F : FlowData a T} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
    {P : GroupSystem n} {w : Coordinates.Range} {A : Graph.Settings}
    {Λ : Finset ℝ} {D₀ Z : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {H : SimpleGraph (Fin n)} {i j : Fin n}
    {chk : Check F S c d D 0 n}
open ChordData (sharp floorV)
open TreeVolume (here spanR)
open VelocityPath (Smooth errorFee)
open ChordFlight (fee fee₀ Near)
variable {cal : Passages.Angles.Calibration F.base} {b l : ℕ} {χ : ℝ}
    {Q : GroupSystem n} {o : Fin n} {e : RoughPin} {y : PhasePoint}
    {V : ℝ → R3} {X : ℝ → PhasePoint}
open FineGate (Sizes Fit Pass gate clamp delay sweep narrow wide)
open Passages.Angles (Calibration)
open ChordData (Pin Close)
variable {Y : ℝ → PhasePoint} {μ : Measure R3} {U : Set RoughPin}
    (pn : Sizes F w Z α k b l n)

structure Trace (chk : Check F S c d D 0 n) (w : Coordinates.Range)
    (cal : Calibration F.base) (α : ℝ) (m : ℕ)
    (i j o : Fin n) (P : GroupSystem n) (e : RoughPin) : Prop where
  ph : Physical P
  bd : Fit P T (spanR F.base w.β)
  free : Smooth F w P i (boxScaleP0 n α)
  init : history P 0 i ∈ Initial.inner F S n
  gate : Pass chk m P j o
  track : AnchorPath.Track w cal α P o
  base : Strip w cal P j o
  reading : Pin P i j e
  chord : Close P i o

def common (P Q : GroupSystem n) (j o : Fin n) :=
  Near P Q j (sharp n) ∧ Near P Q o (sharp n)

def bad (w : Coordinates.Range) (chk : Check F S c d D 0 n) (m : ℕ)
    (X Y : ℝ → PhasePoint) (V : ℝ → R3) :=
  SlowLaunch.meet F.toDensity X Y (sweep n) ∪
    (gate chk m).admitted X 0 V (wide F w D) (delay n) (fine n)

def charge (F : FlowData a T) (w : Coordinates.Range) (cal : Calibration F.base) (D N : ℝ) :=
  ENNReal.ofReal (SlowLaunch.price F.toDensity (AnchorPath.cost w cal)*sweep N) *
    ENNReal.ofReal T +
  Gate.amount F.toDensity (wide F w D) (delay N) (N^(-(0.499:ℝ))) (Route.gain N) (N^Jump.testExp)

theorem bill (dn : 1 ≤ (n:ℝ)) (rp : 0 < R)
    (xc : Continuous X) (yc : Fork.Parent T (AnchorPath.cost w cal) Y)
    (vc : Continuous V) (vs : Branch.Speed V T D) :
    Fork.law T R (bad w chk m X Y V) ≤ charge F w cal D n := by
  have p := zero_lt_one.trans_le dn
  have zn : 0 ≤ wide F w D := zero_le_one.trans (FineGate.wide_one chk w)
  have zs : Branch.Speed V T (wide F w D) := by
    intro t ht s hs
    exact (vs t ht s hs).trans (mul_le_mul_of_nonneg_right
      (by unfold wide; linarith only [(TreeVolume.boundsR F.base w.β).1]) (abs_nonneg _))
  refine (measure_union_le ..).trans (add_le_add (SlowLaunch.total _ xc yc
    (Real.rpow_pos_of_pos p _) (Real.rpow_le_one_of_one_le_of_nonpos dn (by norm_num)) rp) ?_)
  exact (gate chk m).total xc 0 vc zs zn (Real.rpow_pos_of_pos p _)
    (Real.rpow_le_rpow_of_exponent_le dn (by norm_num)) rp (Route.gain_pos p)
    (by change fine n + 0 ≤ fine n; simp)

end
end CoulombR12.Triangle
