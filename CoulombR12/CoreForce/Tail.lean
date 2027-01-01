import CoulombR12.CoreEstimate.Core
import CoulombR12.Prescribed.Stop

/-! The omitted physical mass beyond a common core of radius N to the power −1/2. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CoreForce
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move Returns.Force.go
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (mass impulseError)
open CoreEstimate (Input Motion ActualPair inner)
open Prescribed (spent distance)
variable {β : ℝ} (d : Input cal f β C₇ s H G)
    {Y : IsolatedPair} (l : ActualPair B e G Y)
    (m : Motion B cal f s β K) (ss : f.ss ≤ 1)

def width (N : ℝ) := radius N 1

lemma width_pos (p : 0 < N) : 0 < width N := Marks.radius_pos p zero_lt_one

lemma width_le (p : 0 < N) (q : 0 < Q) (h : Q ≤ 1) : width N ≤ radius N Q := by
  unfold width Passages.radius
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr q) (Real.sqrt_le_sqrt h)

include d in
lemma short : width P.N ≤ H :=
  ((width_le P.hN f.hQ f.hQ1).trans d.long).trans
    (mul_le_of_le_one_left d.short.le f.hQ1)

include d ss in
lemma outside (ht : t ∈ Icc 0 P.t₁) (far : width P.N ≤ |t-s|) :
    slope cal.c C₇ * (f.Q * width P.N) ≤ P.r e.left e.right t := by
  rw [← d.lower]
  rcases le_total |t-s| f.lag with a|a
  · exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left far f.hQ.le).trans (le_add_of_nonneg_left f.p_pos.le))
      d.pos.le).trans (f.radial_profile_at_pin d.date d.central t ht a).1
  have w := f.remote_height d.date d.central ss ht a
  have c := zero_lt_one.trans_le d.toCenter.one
  have p := f.hsep t ht
  have np := P.hN
  have q := f.hQ
  unfold height at w
  have y : radius P.N f.Q ≤ C₇ * P.r e.left e.right t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [radius_sq np q,mul_pow]
    rw [inv_le_iff_one_le_mul₀ (by positivity)] at w ⊢
    linarith only [w]
  have h := (mul_le_of_le_one_left (width_pos np).le f.hQ1).trans (width_le np q f.hQ1)
  exact (mul_le_mul_of_nonneg_left (h.trans y) d.pos.le).trans
    (by rw [←mul_assoc];exact mul_le_of_le_one_left p.le d.capped)

def tail (cal : Calibration B) (C₇ N Q : ℝ) :=
  cal.K2 / slope cal.c C₇ * width N / Q^2

include d ss in
lemma tail_le :
    mass P e.left e.right (Icc 0 P.t₁ \ Icc (s-width P.N) (s+width P.N)) ≤
      tail cal C₇ P.N f.Q := by
  have np := P.hN
  have qp := f.hQ
  have rp := width_pos np
  have sp := d.cp
  let E := Icc 0 P.t₁ \ Icc (s-width P.N) (s+width P.N)
  have h (u) (hu : u ∈ E) := outside d ss hu.1
    (le_of_not_gt fun y => hu.2 (by constructor <;> linarith [(abs_lt.mp y).1,(abs_lt.mp y).2]))
  refine (f.law.cutoff (mul_pos sp (mul_pos qp rp))
    (measurableSet_Icc.diff measurableSet_Icc) sdiff_subset h).2.trans_eq ?_
  change f.K₂ * pulseTheta P.N (slope cal.c C₇ * (f.Q * width P.N)) f.Q * f.Q = _
  unfold pulseTheta tail
  rw [d.toMatch.mass]
  have a : width P.N ^ 2 = P.N⁻¹ := by simpa [width] using radius_sq np zero_lt_one
  field_simp at a ⊢
  linear_combination -cal.K2 * a

end
end CoulombR12.CoreForce
