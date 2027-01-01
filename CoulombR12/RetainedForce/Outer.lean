import CoulombR12.RetainedForce.Inclusion

/-! The true exterior impulse uses the local profile and the second peak. It is at most a constant times R_Q on both sides together. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RetainedForce
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
variable {a b T s t u H G p q Q N c C D L M β ε : ℝ} {K : KeplerSolution}

open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
open JumpArc (slope slope_pos Center)
open CoreEstimate (Match Motion ActualPair inner mulK discrepancy coeff perturb)
open SignedFlight (impulseError)
open Prescribed (spent distance)
variable {n : ℕ} {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P}
    {F : FlowData a T} {B : VlasovBackground} {C₇ : ℝ}
    {f : Profile P e.left e.right} {cal : Calibration B}
attribute [local irreducible] Density.move Returns.Force.go
variable (d : Data cal f C₇ s H G)
    {Y : IsolatedPair} (l : ActualPair B e G Y)
    (m : OrbitAt B e s K)

variable (ss : f.ss ≤ 1)
include d ss in
lemma exterior (ht : t ∈ Icc 0 P.t₁) (far : H ≤ |t-s|) :
    slope cal.c C₇ * radius P.N f.Q ≤ P.r e.left e.right t := by
  rw [←d.lower]
  rcases le_total |t-s| f.lag with a|a
  · exact (d.near ht far a).le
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
  exact (mul_le_mul_of_nonneg_left y d.pos.le).trans
    (by rw [←mul_assoc]; exact mul_le_of_le_one_left p.le d.capped)

def rest (t s H : ℝ) := Icc 0 t \ Icc (s-H) (s+H)
lemma rest_meas (t s H : ℝ) : MeasurableSet (rest t s H) :=
  measurableSet_Icc.diff measurableSet_Icc
lemma far_rest (h : t ∈ rest T s H) : H ≤ |t-s| :=
  le_of_not_gt fun y => h.2 (by constructor <;> linarith [(abs_lt.mp y).1,(abs_lt.mp y).2])

include d ss in
theorem true_tail :
    (∫ u in rest P.t₁ s H, ‖bulkPairForce P e.left e.right u‖) ≤
      cal.K2 / slope cal.c C₇ * radius P.N f.Q := by
  have np := P.hN
  have qp := f.hQ
  have rp := Marks.radius_pos np qp
  have sp := d.cp
  have h (u) (hu : u ∈ rest P.t₁ s H) := exterior d ss hu.1 (far_rest hu)
  simp_rw [CoreForce.pair_norm]
  refine (f.law.cutoff (mul_pos sp rp) (rest_meas ..) sdiff_subset h).2.trans_eq ?_
  change f.K₂ * pulseTheta P.N (slope cal.c C₇ * radius P.N f.Q) f.Q * f.Q = _
  rw [pulseTheta,d.toMatch.mass]
  have a := radius_sq np qp
  field_simp at a ⊢
  linear_combination -cal.K2 * a

end
end CoulombR12.RetainedForce
