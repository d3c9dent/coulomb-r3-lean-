import CoulombR12.RetainedForce.Mass
import CoulombR12.Volume.Separate
import CoulombR12.CoreEstimate.Core

/-! The dyadic comparison of the retained impulse with the true height, followed by the physical weight bound with its logarithm. -/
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

theorem forceg (hs : s ∈ Icc 0 K.T) (eq : K.N = P.N) (cp : 0 < c)
    (pl : f.p ≤ 2*p) (ql : f.Q ≤ 2*q) :
    spent (force K s c p q) K.T ≤
      8/c^2 * (f.Q * Real.sqrt (f.Dscale / effective P.N f.Q)) := by
  have pp : 0 < p := by linarith [f.p_pos]
  have qp : 0 < q := by linarith [f.hQ]
  refine (mass hs cp pp qp).trans ?_
  rw [eq,←f.relations.2.2,pulseTheta]
  have h := P.hN
  have g := f.p_pos
  have l := f.hQ
  have u := mul_le_mul pl ql l.le (by positivity)
  field_simp
  linarith

lemma by_weight (d : cal.Applies e) (n₃ : 3 ≤ P.N) (A : Graph.Settings)
    (u : f.Q = e.initialScale) :
    f.Q * Real.sqrt (f.Dscale / effective P.N f.Q) ≤
    P.N^(-(1/2:ℝ))*Real.sqrt ((A.A/cal.lower)*Real.log P.N*Dates.mass B A e) := by
  have l := Volume.lower_peak d n₃ A
  have eq : f.Dscale = primary e := by rw [f.peak_eq,u];rfl
  rw [←eq,←u] at l
  have np := P.hN
  have qp := f.hQ
  have dp := f.Dscale_pos
  have ep : 0 < effective P.N f.Q := by unfold effective;positivity
  have ap := A.ap
  have lp := cal.lp
  have logged := log_pos_of_three_le n₃
  have nn : 0 ≤ Dates.mass B A e := measureReal_nonneg
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity),
    ←Real.rpow_mul_natCast np.le,show -(1/2:ℝ)*(↑(2:ℕ):ℝ) = -1 by norm_num,
    Real.rpow_neg_one,effective]
  field_simp
  linarith only [l]

end
end CoulombR12.RetainedForce
