import CoulombR12.LaunchReading.Impulse

/-! Uniform displacement of each of the two preimages, linear in the actual deflection and primitive. -/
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

def offset (F : FlowData a T) (cal : Calibration F.base) (β C₇ : ℝ) :=
  SignedFlight.error F.base.L0*(2+cal.K2) +
    growth F.toDensity*(debit cal C₇+2+tailCost cal β+cal.K2)

lemma debit_pos (cal : Calibration B) (one : 1 ≤ C₇) : 0 < debit cal C₇ := by
  have l := zero_lt_one.trans_le one
  have h := slope_pos cal.cp l.le
  unfold debit
  positivity [cal.tp,cal.pos2,CoreEstimate.inner_pos cal one]

lemma offset_pos (F : FlowData a T) (cal : Calibration F.base) (β : ℝ) (one : 1 ≤ C₇) :
    0 < offset F cal β C₇ := by
  have y : 0 ≤ tailCost cal β := by unfold tailCost Scattering.error;positivity
  unfold offset SignedFlight.error
  positivity [growth_pos F.toDensity,cal.pos2,debit_pos cal one]

lemma algebra (d : Input cal₀ f β C₇ s H G) :
    SignedFlight.error F.base.L0 * (2*G+cal₀.K2*pulse f) +
    growth F.toDensity * (CoreEstimate.price e cal₀ C₇ G + tailCost cal₀ β * G) ≤
    offset F cal₀ β C₇ * (G+pulse f) := by
  have l := pulse_pos f
  have i := cal₀.pos2
  have g := d.gp
  have h := debit_pos cal₀ d.toCenter.one
  have y : 0 ≤ tailCost cal₀ β := by unfold tailCost Scattering.error;positivity
  have x : 0 ≤ SignedFlight.error F.base.L0 := by unfold SignedFlight.error;positivity
  rw [offset,add_mul,mul_assoc (SignedFlight.error _),mul_assoc (growth _)]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ x)
    (mul_le_mul_of_nonneg_left ?_ (growth_pos _).le)
  · linarith only [mul_pos i g,l]
  unfold CoreEstimate.price
  linarith only [paid d.toMatch,mul_pos h l,mul_pos i g,mul_nonneg y l.le,l]

lemma locate (d : Input cal₀ f β C₇ s H G) (r : SignedFlight.Side e i j)
    (l : ‖history P s i-x‖ ≤ CoreEstimate.price e cal₀ C₇ G)
    (h : dist x y ≤ tailCost cal₀ β * G) :
    dist (history P 0 i) (lift F s y) ≤ offset F cal₀ β C₇*(G+pulse f) := by
  have date : s ∈ Icc 0 T := Icc_subset_Icc_right d.actual.stop d.date
  refine (dist_triangle _ (lift F s (history P s i)) _).trans
    ((add_le_add (undo d r) ?_).trans (algebra d))
  exact ((F.toDensity.move_lipschitz date F.origin).dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left ((dist_triangle _ x _).trans
      (add_le_add ((dist_eq_norm ..).trans_le l) h)) (growth_pos _).le)

end
end CoulombR12.LaunchReading
