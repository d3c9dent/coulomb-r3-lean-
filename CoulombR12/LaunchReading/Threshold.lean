import CoulombR12.LaunchReading.Independent

/-! The same fixed c₂ in the small-speed and small-deflection alternatives. -/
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

def epsilon (F : FlowData a T) (cal : Calibration F.base) (β C₇ c : ℝ) :=
  min 1 (c/(2*charge F cal β C₇*(1+cal.theta)))

def threshold (F : FlowData a T) (cal : Calibration F.base) (β C₇ c : ℝ) :=
  epsilon F cal β C₇ c ^ 2

def Weak (f : Profile P e.left e.right) (c₂ ρ : ℝ) :=
  f.Q ≤ c₂*ρ^2 ∨ f.Dscale ≤ c₂*ρ^4*effective P.N f.Q

lemma epsilon_pos (F : FlowData a T) (cal : Calibration F.base) (β : ℝ)
    (h : 1 ≤ C₇) (cp : 0 < c) : 0 < epsilon F cal β C₇ c := by
  unfold epsilon
  positivity [charge_pos F cal β h,cal.tp]

lemma threshold_pos (F : FlowData a T) (cal : Calibration F.base) (β : ℝ)
    (h : 1 ≤ C₇) (cp : 0 < c) : 0 < threshold F cal β C₇ c :=
  pow_pos (epsilon_pos F cal β h cp) _

lemma pulse_small (m : Match cal f) (rp : 0 < ρ) (ru : ρ ≤ 1)
    (lp : 0 < L) (lu : L ≤ 1) (weak : Weak f (L^2) ρ) :
    pulse f ≤ (1+cal.theta)*L*ρ := by
  have a := cal.tp
  have pp := f.hQ
  have h : ρ^2 ≤ ρ := pow_le_of_le_one rp.le ru (by decide : (2:ℕ) ≠ 0)
  rcases weak with small|small
  · have l : f.Q ≤ L*ρ := small.trans (mul_le_mul
      (pow_le_of_le_one lp.le lu (by decide : (2:ℕ) ≠ 0)) h (by positivity) lp.le)
    unfold pulse
    rw [mul_assoc (1+cal.theta)]
    exact mul_le_mul (m.deflect.trans (le_add_of_nonneg_left one_pos.le)) l pp.le (by positivity)
  have ep : 0 < effective P.N f.Q := by unfold effective;positivity [P.hN]
  have l := (div_le_iff₀ ep).mpr small
  have v : pulseTheta P.N f.p f.Q ≤ L*ρ^2 := by
    rw [f.relations.2.2]
    exact (Real.sqrt_le_sqrt l).trans_eq (by
      rw [show L^2*ρ^4 = (L*ρ^2)^2 by ring,Real.sqrt_sq (by positivity)])
  exact (mul_le_mul v f.hQ1 pp.le (by positivity)).trans (by
    rw [mul_one,mul_assoc (1+cal.theta)]
    exact (mul_le_mul_of_nonneg_left h lp.le).trans
      (le_mul_of_one_le_left (by positivity) (by linarith)))

theorem small_cost (m : Match cal₀ f) (one : 1 ≤ C₇) (cp : 0 < c)
    (rp : 0 < ρ) (ru : ρ ≤ 1)
    (weak : Weak f (threshold F cal₀ β C₇ c) ρ) :
    charge F cal₀ β C₇*pulse f ≤ c*ρ/2 := by
  have h := charge_pos F cal₀ β one
  have y := cal₀.tp
  have l := pulse_small m rp ru (epsilon_pos F cal₀ β one cp) (min_le_left ..) weak
  have b : epsilon F cal₀ β C₇ c ≤ c/(2*charge F cal₀ β C₇*(1+cal₀.theta)) := min_le_right ..
  rw [le_div_iff₀ (by positivity)] at b
  exact (mul_le_mul_of_nonneg_left l h.le).trans (by
    linarith only [mul_le_mul_of_nonneg_right b rp.le])

end
end CoulombR12.LaunchReading
