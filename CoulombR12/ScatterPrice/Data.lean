import CoulombR12.LaunchReading.Record
import CoulombR12.PlainJump.Frame

/-! Actual pin data and the dyadic lower and upper radius and speed bounds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ScatterPrice
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (Budget impulseError)
variable {β : ℝ}

open SignedFlight (start)
open Repeat (impulse)
variable {cal₀ : Calibration F.base}
open CoreEstimate (Input Journey Match speedCost debit)
open Scattering (halfCore)
open ScatteredPair (Wside highPin tailCost driftCost)
open Returns (growth growth_pos Threshold Weights)
open JumpReading (lift)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
  {x y : PhasePoint} {η L₁ c₁ ρ E : ℝ}
variable {k : Bool}
variable {ξ : ℝ}
open PinMoment (pin)
open TreeVolume (pre scale infR spanR boundsR)
open PinDensity (scaleP)
open KeplerVolume (Sample)
open LaunchReading (threshold Weak tests enlargement rate)
variable {w : Coordinates.Range} {A₁ : Graph.Settings} {Y : Set Sample} {y₀ : Sample}

/-- A central physical pin with its actual parent, unsheared relative phase,
fixed speed and height bins, and a bound D on each off-pair primitive. -/
structure Data (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended))
    (cal : Calibration F.base) (w : Coordinates.Range) (A : Graph.Settings)
    (M q h r D : ℝ) (f : Profile P e.left e.right) (y : Sample) : Prop extends Match cal f where
  number : P.N = n
  actual : Actual F.base P
  init : ∀ i, history P 0 i ∈ Initial.inner F S n
  speeds : f.Q ∈ Icc q (2*q)
  heights : f.Dscale ∈ Icc h (2*h)
  dates : y.2.1 ∈ Dates.band e M ∩ Dates.domain A e
  ranges : TreeVolume.Ranges P F.base A.A w.β e.left e.right (pin y.2.1)
  root : y.1 = history P (pin y.2.1) e.left
  diff : (pre y.2).2 = history P (pin y.2.1) e.right-history P (pin y.2.1) e.left
  floor : radius P.N f.Q ≤ r
  ext : signal F.base e P.t₁ ≤ 2*D

def center (cal : Calibration B) (M : ℝ) := max 1 (JumpTest.center cal M)

lemma center_one (cal : Calibration B) (M : ℝ) : 1 ≤ center cal M := le_max_left ..

variable (d : Data F S cal₀ w A₁ M q h r D f y₀)
include d

lemma Data.date : pin y₀.2.1 ∈ Icc 0 P.t₁ :=
  ⟨le_max_right ..,max_le d.dates.2.2 d.actual.ph.nn⟩

lemma Data.time : y₀.2.1 ∈ Icc (-A₁.Tbar) T :=
  ⟨(neg_le_neg (min_le_left ..)).trans d.dates.2.1,d.dates.2.2.trans d.actual.stop⟩

lemma Data.position :
    P.r e.left e.right (pin y₀.2.1) ≤ center cal₀ M * f.p := by
  refine (JumpTest.close (M:=M) d.toMatch d.date ((Moments.band_pin d.speed d.dates.1).trans
    (mul_le_mul_of_nonneg_right (by linarith : M ≤ M+3) f.h_pos.le))).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_right ..) f.p_pos.le

lemma Data.dyadic (qp : 0 < q) (hp : 0 < h) :
    scaleP n q h/2 ≤ f.p ∧ f.p ≤ scaleP n q h := by
  have l := JumpReading.dyadic P.hN qp hp d.speeds d.heights
  rw [←f.relations.1,d.number] at l
  exact l

lemma Data.min_shift (qp : 0 < q) (hp : 0 < h) :
    scaleP n q h/2 ≤ ‖(pre y₀.2).2.1‖ ∧
    ‖(pre y₀.2).2.1‖ ≤ center cal₀ M * scaleP n q h ∧
    q/cal₀.Cq ≤ scale n (pre y₀.2).2 := by
  have b := d.dyadic qp hp
  have u := JumpReading.scale_eq d.diff
  rw [u.1,←d.number,u.2,d.number]
  have c := (f.hq _ d.date).1
  rw [d.ratio] at c
  exact ⟨b.1.trans (f.minimum _ d.date),d.position.trans
    (mul_le_mul_of_nonneg_left b.2 (zero_le_one.trans (center_one ..))),
    (div_le_div_of_nonneg_right d.speeds.1 (zero_le_one.trans cal₀.cq)).trans c⟩

end
end CoulombR12.ScatterPrice
