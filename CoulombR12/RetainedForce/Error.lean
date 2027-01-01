import CoulombR12.RetainedForce.Outer
import CoulombR12.RetainedForce.Inner
import CoulombR12.RetainedForce.Weight

/-! The two complementary tails count separately. The full discrepancy is bounded uniformly even at a partial half-core. -/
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

include d m in
lemma inside : Icc 0 P.t₁ ⊆ Icc 0 K.T :=
  Icc_subset_Icc_right (d.actual.stop.trans_eq m.total.symm)

include d m in
theorem force_tail (i : Bin f C₇ c p q) :
    (∫ u in rest P.t₁ s H, ‖force K s c p q u‖) ≤
      32/c^2 * radius P.N f.Q := by
  have np := P.hN
  have qp := f.hQ
  have cp := i.cp
  have qv := i.qp
  have hp := d.short
  refine (outside (inside d m d.date) cp i.pp qv hp (rest_meas ..)
    (sdiff_subset.trans (inside d m)) (fun _ h => far_rest h)).trans ?_
  rw [m.count]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail_price np qp hp d.long) (by positivity
    : 0 ≤ 32/c^2))
  have h := pow_le_pow_left₀ qp.le i.ql 2
  field_simp
  nlinarith

def charge (cal : Calibration B) (C₇ c : ℝ) :=
  inner cal C₇ + (cal.K2 / slope cal.c C₇ + 32/c^2)

include d l m in
theorem error (i : Bin f C₇ c p q) (ss : f.ss ≤ 1) :
    distance P.t₁ (bulkPairForce P e.left e.right) (force K s c p q) ≤ charge cal C₇ c * G := by
  have h₁ := (SignedFlight.pair_cont d.actual e.left e.right).integrableOn_compact
    (μ:=volume) isCompact_Icc
  have h₂ := (int K s c p q).mono_set (inside d m)
  have h₃ : IntegrableOn (fun t => ‖bulkPairForce P e.left e.right t - force K s c p q t‖)
      (Icc 0 P.t₁) := (h₁.sub h₂).norm
  have a : (∫ t in rest P.t₁ s H, ‖bulkPairForce P e.left e.right t - force K s c p q t‖) ≤
      (cal.K2 / slope cal.c C₇ + 32/c^2) * G := by
    have v : IntegrableOn (fun t => ‖bulkPairForce P e.left e.right t‖)
        (rest P.t₁ s H) := (h₁.mono_set sdiff_subset).norm
    have w : IntegrableOn (fun t => ‖force K s c p q t‖)
        (rest P.t₁ s H) := (h₂.mono_set sdiff_subset).norm
    refine (integral_mono (h₃.mono_set sdiff_subset) (v.add w) (fun t => norm_sub_le _ _)).trans ?_
    refine (integral_add v w).le.trans ?_
    refine (add_le_add (true_tail d ss) (force_tail d m i)).trans ?_
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_left d.radius_le (by positivity [d.cp,cal.pos2])
  have t := setIntegral_sdiff (measurableSet_Icc.inter (show MeasurableSet (Icc (s-H) (s+H)) from measurableSet_Icc)) h₃ inter_subset_left
  rw [show Icc 0 P.t₁ \ (Icc 0 P.t₁ ∩ Icc (s-H) (s+H)) = rest P.t₁ s H by
    ext;simp [rest] ] at t
  rw [t] at a
  rw [charge,add_mul]
  exact (sub_le_iff_le_add'.mp a).trans (add_le_add (central d l m i) le_rfl)

end
end CoulombR12.RetainedForce
