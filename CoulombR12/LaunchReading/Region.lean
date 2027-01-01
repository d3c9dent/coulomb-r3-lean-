import CoulombR12.LaunchReading.Signal
import CoulombR12.LaunchReading.Threshold

/-! Retaining the actual occupied preimages at small tolerance and a fixed compact bound otherwise. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LaunchReading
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

def rate (F : FlowData a T) (cal : Calibration F.base) (β C₇ c M : ℝ) :=
  max (DatedPin.factor F (speed cal β) M/c) (4*charge F cal β C₇/c)

def range (F : FlowData a T) (cal : Calibration F.base) (β C₇ : ℝ) :=
  F.c₀ + charge F cal β C₇*(4*ScatteredPair.tolerance cal C₇+cal.theta)

lemma rate_pos (F : FlowData a T) (cal : Calibration F.base) (β M : ℝ)
    (one : 1 ≤ C₇) (cp : 0 < c) : 0 < rate F cal β C₇ c M :=
  lt_of_lt_of_le (by positivity [charge_pos F cal β one]) (le_max_right ..)

lemma rate_bound (F : FlowData a T) (cal : Calibration F.base) (β C₇ M : ℝ) (cp : 0 < c) :
    DatedPin.factor F (speed cal β) M ≤ c*rate F cal β C₇ c M :=
  (div_le_iff₀' cp).mp (le_max_left ..)

abbrev moved (F : FlowData a T) (cal : Calibration F.base) (β C₇ r D : ℝ)
    (f : Profile P e.left e.right) :=
  charge F cal β C₇*(2*(r+D)+pulse f)

lemma within (d : ScatteredPair.Pin cal₀ f β C₇ ξ s r D) (cp : 0 < c)
    (weak : Weak f (threshold F cal₀ β C₇ c) (S.s n))
    (small : rate F cal₀ β C₇ c M*(enlargement F cal₀ β C₇*(r+D)) ≤ S.s n) :
    moved F cal₀ β C₇ r D f ≤ c*S.s n := by
  have one := f.pin_one d.date d.central
  have l := small_cost d.toMatch one cp (S.pos n) (S.bound n) weak
  have x : 4*charge F cal₀ β C₇ ≤ c*rate F cal₀ β C₇ c M :=
    (div_le_iff₀' cp).mp (le_max_right ..)
  have u := (Marks.radius_pos P.hN f.hQ).trans_le d.radius_le
  have y := add_nonneg u.le d.nonneg
  have h := le_mul_of_one_le_left y (enlargement_one F cal₀ β one)
  have b := (mul_le_mul_of_nonneg_left h (rate_pos F cal₀ β M one cp).le).trans small
  unfold moved
  linarith only [l,mul_le_mul_of_nonneg_right x y,mul_le_mul_of_nonneg_left b cp.le]

lemma bounded (d : ScatteredPair.Pin cal₀ f β C₇ ξ s r D)
    (ini : history P 0 i ∈ Initial.inner F S n)
    (a : dist (history P 0 i) z ≤ moved F cal₀ β C₇ r D f) :
    z ∈ closedBall 0 (range F cal₀ β C₇) := by
  have b := Initial.inner_bound F S n ini
  have h := f.pin_one d.date d.central
  have p := ScatteredPair.tolerance_pos cal₀ h F.base.hT
  have k := mul_le_of_le_one_right p.le f.hQ1
  have g : pulse f ≤ cal₀.theta :=
    (mul_le_mul d.deflect f.hQ1 f.hQ.le cal₀.tp.le).trans_eq (mul_one _)
  rw [mem_closedBall,range,add_comm]
  refine (dist_triangle _ (history P 0 i) _).trans (add_le_add ?_ b)
  rw [dist_comm]
  exact a.trans (mul_le_mul_of_nonneg_left
    (by linarith only [d.small.trans k,d.off.trans k,g]) (charge_pos F cal₀ β h).le)

end
end CoulombR12.LaunchReading
