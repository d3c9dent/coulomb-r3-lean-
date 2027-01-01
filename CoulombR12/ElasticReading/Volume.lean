import CoulombR12.ElasticReading.After

/-! The late-time elastic gain, with no loss of a power at the central inverse. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ElasticReading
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
open ElasticEnergy (bound seed inside Buffer)
open Returns (Seed)
open ScatterPrice (Data center center_one small c₂)
variable {α τ d ψ ω γ : ℝ} {Λ : Finset ℝ}

def volumeRate (cal : Calibration B) (M : ℝ) :=
  2*unitBallVolumeR3*(center cal M)^3

lemma rate_nn (cal : Calibration B) (M : ℝ) : 0 ≤ volumeRate cal M := by
  have w := zero_lt_one.trans_le (center_one cal M)
  unfold volumeRate
  positivity [unitBallVolumeR3_nonneg]

lemma volume_allow (S : Threshold W₀ (Initial.law F.extended)) (cal : Calibration F.base)
    (β : ℝ) (hyp : Returns.Admissible W₀ F.toDensity) (ap : 0 < α) :
    ∀ᶠ n : ℕ in atTop, volume (allow F S n cal β ((n:ℝ)^(-α))) ≤
      ENNReal.ofReal ((n:ℝ)^(-α/3)) := by
  filter_upwards [ElasticVolume.allowed_vol hyp S (ElasticEnergy.positive F.base β cal)
    (Initial.lag_pos F) ap] with n l
  exact ((chart_vol F).measure_preimage_le _).trans l

theorem price (nn : 3 ≤ (n:ℝ)) (size : infR F.base w.β / n ≤ 1)
    (qp : 0 < q) (hp : 0 < h) (dp : 0 ≤ D)
    (large : ScatteredPair.Large cal₀ w.β (center cal₀ M) (1/2) n)
    (level : (n:ℝ)^(1/2:ℝ) ≤ h) (narrow : r+D ≤ small cal₀ M*q)
    (buf : Buffer F S p n) (pay : ScatteredPair.price F cal₀ w.β (center cal₀ M)*(r+D) ≤ p)
    (vol : volume (allow F S n cal₀ w.β p) ≤ ENNReal.ofReal R)
    (all : ∀ y ∈ Y, After F S n cal₀ w A₁ M q h r D y) :
    ScatterPrice.switched F.base w A₁ n q h Y ≤ ENNReal.ofReal
      (ScatterPrice.coefficient cal₀ w.β A₁ * volumeRate cal₀ M * Real.log n * R / h) := by
  have np : 0 < (n:ℝ) := by linarith
  have z := ScatteringPin.volume_both np (Y:=Y)
    (fun y i => (all y i).capture qp hp dp large level narrow buf pay)
  have g := zero_lt_one.trans_le (center_one cal₀ M)
  have i := PinDensity.scale_pos np qp hp
  have v : volume Y ≤ ENNReal.ofReal (volumeRate cal₀ M*R/q * scaleP n q h ^ 3 * q) := by
    refine (z.trans (mul_le_mul_right (mul_le_mul_right vol _) _)).trans_eq ?_
    rw [IntervalBackground.volume_closedBall_R3 _ (by positivity),
      show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num,
      ←ENNReal.ofReal_mul (by positivity [unitBallVolumeR3_nonneg]),←ENNReal.ofReal_mul (by norm_num)]
    unfold volumeRate
    congr 1
    field_simp
  exact (ScatterPrice.product nn size qp hp (fun _ h => (all _ h).carries) v).trans_eq
    (by congr 1;field_simp)

end
end CoulombR12.ElasticReading
