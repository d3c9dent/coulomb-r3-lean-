import CoulombR12.ScatteredPair.Visit
import CoulombR12.JumpScale.Slack

/-! Fixed positive tolerances, the height window, and the two half-core lengths. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ScatteredPair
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
open CoreEstimate Scattering
variable {k : Bool}
variable {ξ : ℝ}

def tolerance (cal : Calibration B) (C₇ : ℝ) :=
  min (slope cal.c C₇*cell B.T B.L0/3) (slope cal.c C₇/(8*inner cal C₇))

lemma tolerance_pos (cal : Calibration B) (h : 1 ≤ C₇) (hp : 0 < B.T) :
    0 < tolerance cal C₇ := by
  have s := slope_pos cal.cp (zero_le_one.trans h)
  have i := inner_pos cal h
  have l := (cell_spec hp B.hL0).1
  unfold tolerance
  positivity

structure Large (cal : Calibration B) (β C₇ ξ N : ℝ) : Prop where
  funds : JumpScale.Small cal C₇ β (ξ/5) N
  high : highPin cal β C₇ ≤ N^ξ
  full : cal.theta^2*4^4 ≤ N^ξ

theorem large (cal : Calibration B) (β C₇ : ℝ) (xp : 0 < ξ) :
    ∀ᶠ N in atTop, Large cal β C₇ ξ N := by
  have l := tendsto_rpow_atTop xp
  filter_upwards [JumpScale.small cal C₇ β (by positivity : 0 < ξ/5),
    l.eventually_ge_atTop (highPin cal β C₇),l.eventually_ge_atTop (cal.theta^2*4^4)]
    with N p q r
  exact ⟨p,q,r⟩

lemma scales (m : Match cal f) (u : Large cal β C₇ ξ P.N)
    (level : P.N^ξ ≤ f.Dscale) :
    highPin cal β C₇ ≤ f.Dscale ∧
    4^4 ≤ effective P.N f.Q ∧ radius P.N f.Q / f.Q ≤ halfCore P.N f.Q := by
  have e := f.deflection m.deflect
  have i := le_of_mul_le_mul_left ((u.full.trans level).trans e) (pow_pos cal.tp 2)
  have q := f.hQ
  have r := Marks.radius_pos P.hN q
  exact ⟨u.high.trans level,i,halfCore_le P.hN q i (by rw [mul_div_cancel₀ _ q.ne'];linarith)⟩

lemma drift_pos (F : FlowData a T) (cal : Calibration F.base) (β : ℝ) (c : 1 ≤ C₇) :
    0 < driftCost F cal β C₇ := by
  have l := zero_lt_one.trans_le c
  have t := cal.tp
  have p := cal.pos2
  have s := slope_pos cal.cp l.le
  have i := inner_pos cal c
  have g := Returns.growth_pos F.toDensity
  have y : 0 ≤ tailCost cal β := by unfold tailCost Scattering.error; positivity
  unfold driftCost drift SignedFlight.error debit
  positivity

end
end CoulombR12.ScatteredPair
