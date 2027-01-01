import CoulombR12.ScatterPrice.Narrow

/-! Uniform subpower capacity and fixed coefficients for the two alternatives in the price. -/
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

def gain (F : FlowData a T) (cal : Calibration F.base) (β M : ℝ) :=
  2*unitBallVolumeR3*(center cal M)^3*(enlargement F cal β (center cal M))^2

def full (cal : Calibration B) (β A M : ℝ) :=
  unitBallVolumeR3 * OrdinaryCost.cost (spanR B β) (width cal β M) (B.T + A)

def limit (F : FlowData a T) (cal : Calibration F.base) (β A M : ℝ) :=
  max (gain F cal β M) (full cal β A M / (small cal M)^2)

lemma full_nn (cal : Calibration B) (β M : ℝ) (ap : 0 ≤ A) :
    0 ≤ full cal β A M := by
  have b := unitBallVolumeR3_nonneg
  have w := width_pos cal β M
  have u := zero_le_one.trans (boundsR B β).1
  have t := B.hT
  unfold full OrdinaryCost.cost OrdinaryCost.ball
  positivity

lemma limit_nn (F : FlowData a T) (cal : Calibration F.base) (β A M : ℝ) :
    0 ≤ limit F cal β A M := by
  apply le_trans _ (le_max_left ..)
  have p := zero_lt_one.trans_le (center_one cal M)
  unfold gain
  positivity [unitBallVolumeR3_nonneg]

lemma Data.tol (d : Data F S cal₀ w A₁ M q h r D f y₀)
    (nn : 1 ≤ (n:ℝ)) (dp : 0 ≤ D) :
    (n:ℝ)^(-(1:ℝ)) ≤ enlargement F cal₀ w.β (center cal₀ M)*(r+D) := by
  have v := (Marks.radius_pos P.hN f.hQ).trans_le d.floor
  apply le_trans _ (le_mul_of_one_le_left (add_nonneg v.le dp)
    (LaunchReading.enlargement_one F cal₀ w.β (center_one ..)))
  apply le_trans _ ((d.floor.trans (le_add_of_nonneg_right dp)))
  have k : (n:ℝ)^(-(1:ℝ)) ≤ Marks.wide n 0 f.Q := by
    apply le_trans _ (Marks.split (zero_lt_one.trans_le nn) f.hQ f.hQ1)
    apply Real.rpow_le_rpow_of_exponent_le nn
    norm_num
  rw [d.number]
  simpa [Marks.wide] using k

abbrev Budget (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended)) (n : ℕ)
    (cal : Calibration F.base) (w : Coordinates.Range) (A : Graph.Settings)
    (M c η : ℝ) :=
  LaunchCost.Capacity F S n c (rate F cal w.β (center cal M) c M) A.Tbar
    (LaunchReading.speed cal w.β) M (LaunchReading.range F cal w.β (center cal M)) η

theorem budgets (S : Threshold W₀ (Initial.law F.extended)) (cal : Calibration F.base)
    (w : Coordinates.Range) (A : Graph.Settings) (mp : 0 ≤ M)
    (cp : 0 < c) (safe : LaunchCost.Safe F S c)
    (ret : Returns.returnCondition W₀ F.toDensity) (ep : 0 < η) :
    ∀ᶠ n in atTop, Budget F S n cal w A M c η :=
  LaunchCost.capacity S ret _ A.tp.le (LaunchReading.speed_one ..) mp
    (LaunchReading.rate_pos F cal w.β M (center_one ..) cp) ep cp safe
    (LaunchReading.rate_bound F cal w.β _ M cp)

end
end CoulombR12.ScatterPrice
