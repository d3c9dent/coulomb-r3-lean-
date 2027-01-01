import CoulombR12.RepeatVolume.Measure

/-! The gain covers the seed loss, root overhead and all prescribed allowances. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatVolume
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
    (off : marks a₀ = ∅)
open RepeatPins (Trace Place endPin)
open VelocityVolume (area plain)
open RepeatMeasure (price)
open Returns (Weights Threshold)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {u : H.verts} {j₀ : Ed a₀.q}
    {chk : Comparison.Check F S c₀ d₁ D₁ 0 n}
    (site : Place a₀ x y u z j₀ j l)
    (cp : 0 ≤ C) (sc : RepeatHit.Size F w l n)

def Margin (w : Coordinates.Range) (A : Graph.Settings) (θ v : ℝ) :=
  RepeatTree.cost w + 3*w.p.sigma + overhead A v + 10*θ + 24*v*w.g ≤ Initial.ud

theorem pay (nn : 1 ≤ (n:ℝ)) (vp : 0 ≤ v) (p : Margin w A θ v)
    (cost : RepeatMeasure.ReadyFee F w A C n) :
    RepeatTree.price w n * (power n (overhead A v) *
      (price F w A C n * area F w)) ≤ Seeds.target θ v a₀ := by
  have bound : (Specification.insideCost a₀.q a₀.J:ℝ) ≤ 2*w.g := by
    exact_mod_cast VelocityTest.inside_le a₀
  have np := zero_lt_one.trans_le nn
  have y : price F w A C n * area F w ≤ power n (-Initial.ud) :=
    (mul_le_mul_left (le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞) ≤ 2)) _).trans cost
  refine (mul_le_mul_right (mul_le_mul_right y _) _).trans ?_
  change power n (RepeatTree.cost w - (1-3*w.p.sigma)) * _ ≤ _
  rw [← power_plus np,← power_plus np,Seeds.target]
  apply power_le nn
  unfold Margin at p
  linarith only [p,mul_le_mul_of_nonneg_left bound vp]

end
end CoulombR12.RepeatVolume
