import CoulombR12.PhysicalClamp.Core

/-! Full force error up to the stop. The constant does not depend on the observed duration or on the dyadic scales. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PhysicalClamp
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
variable {a b T s t u H G p q Q N c C D L M β ε : ℝ} {K : KeplerSolution}

open RetainedForce
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
open JumpArc (slope slope_pos Center)
open CoreEstimate (Match Motion ActualPair inner mulK discrepancy coeff perturb)
open SignedFlight (impulseError)
open Prescribed (spent distance)
variable {n : ℕ} {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P}
    {F : FlowData a T} {B₀ : VlasovBackground} {C₇ : ℝ}
    {f : Profile P e.left e.right} {cal : Calibration B₀}
attribute [local irreducible] Density.move Returns.Force.go
variable (d : Data cal f C₇ s H G)
    {Y : IsolatedPair} (l : ActualPair B₀ e G Y)
    (m : OrbitAt B₀ e s K)
variable (R : ClampedField.Scale) (h : R.small ≤ 1/4) (rn : R.n = P.N)
    (i₀ : Bin f C₇ R.c R.p R.q)

def debit (cal : Calibration B₀) (C₇ c : ℝ) :=
  inner cal C₇ + (cal.K2 / slope cal.c C₇ + 128/c^2)

include d l m rn i₀ in
theorem error (ss : f.ss ≤ 1) :
    distance P.t₁ (bulkPairForce P e.left e.right) (B R h K s) ≤ debit cal C₇ R.c * G := by
  have h₁ := (SignedFlight.pair_cont d.actual e.left e.right).integrableOn_compact
    (μ:=volume) isCompact_Icc
  have h₂ := (B_int R h K s).mono_set (inside d m)
  have h₃ : IntegrableOn (fun t => ‖bulkPairForce P e.left e.right t - B R h K s t‖)
      (Icc 0 P.t₁) := (h₁.sub h₂).norm
  have a : (∫ t in rest P.t₁ s H, ‖bulkPairForce P e.left e.right t - B R h K s t‖) ≤
      (cal.K2 / slope cal.c C₇ + 128/R.c^2) * G := by
    have v : IntegrableOn (fun t => ‖bulkPairForce P e.left e.right t‖)
        (rest P.t₁ s H) := (h₁.mono_set sdiff_subset).norm
    have w : IntegrableOn (fun t => ‖B R h K s t‖)
        (rest P.t₁ s H) := (h₂.mono_set sdiff_subset).norm
    refine (integral_mono (h₃.mono_set sdiff_subset) (v.add w) (fun t => norm_sub_le _ _)).trans ?_
    refine (integral_add v w).le.trans ?_
    refine (add_le_add (true_tail d ss) (tail d m R h rn i₀)).trans ?_
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_left d.radius_le (by positivity [d.cp,cal.pos2])
  have t := setIntegral_sdiff (measurableSet_Icc.inter (show MeasurableSet (Icc (s-H) (s+H)) from measurableSet_Icc)) h₃ inter_subset_left
  rw [show Icc 0 P.t₁ \ (Icc 0 P.t₁ ∩ Icc (s-H) (s+H)) = rest P.t₁ s H by
    ext;simp [rest] ] at t
  rw [t] at a
  rw [debit,add_mul]
  exact (sub_le_iff_le_add'.mp a).trans (add_le_add (center d l m R h rn i₀) le_rfl)

end
end CoulombR12.PhysicalClamp
