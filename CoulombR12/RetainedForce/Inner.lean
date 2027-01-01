import CoulombR12.RetainedForce.Inclusion

/-! The combined estimate in encounter:Kerror for the whole available core. The retained force agrees there with the ordinary Kepler force. -/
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

variable (i₀ : Bin f C₇ c p q)
include d l m i₀ in
theorem central :
    (∫ u in available P.t₁ s H, ‖bulkPairForce P e.left e.right u - force K s c p q u‖) ≤
      inner cal C₇*G := by
  have a := (core d l m).2.2
  have eq :
      (∫ u in available P.t₁ s H, ‖impulseError P e.left e.right K u‖) =
      2*(∫ u in available P.t₁ s H, ‖bulkPairForce P e.left e.right u - force K s c p q u‖) := by
    rw [←integral_const_mul]
    apply setIntegral_congr_fun (measurableSet_Icc.inter measurableSet_Icc)
    intro u hu
    dsimp only
    rw [at_date (retained d l m i₀ hu),m.count,bulkPairForce,←smul_sub,
      impulseError,div_eq_mul_inv,←smul_smul,norm_smul (2:ℝ),
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [a,eq]

include d l m i₀ in
theorem kerror {t : ℝ} (ht : t ∈ available P.t₁ s H) :
    ‖P.vRel e.left e.right t - K.v t‖ +
      (∫ u in available P.t₁ s H, ‖bulkPairForce P e.left e.right u - force K s c p q u‖) ≤
    2*inner cal C₇*G := by
  rw [mul_assoc,two_mul]
  exact add_le_add ((core d l m).2.1 t ht) (central d l m i₀)

end
end CoulombR12.RetainedForce
