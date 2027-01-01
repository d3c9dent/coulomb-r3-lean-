import CoulombR12.PhysicalClamp.Clipped

/-! The finite Kepler comparison agrees exactly on the observed core. Treat zero as a null time, and bound the rest by the clamped radial envelope. -/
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

include d l m rn i₀ in
theorem trajectory (ht : t ∈ available P.t₁ s H) :
    pos R h K s t = K.z t ∧ vel R h K s t = K.v t ∧
    field R h K s t = force K s R.c R.p R.q t :=
  same R h (m.count.trans rn.symm) (retained d l m i₀ ht)

include d l m rn i₀ in
theorem center :
    (∫ t in available P.t₁ s H, ‖bulkPairForce P e.left e.right t - B R h K s t‖) ≤
      inner cal C₇*G := by
  refine le_trans (le_of_eq ?_) (RetainedForce.central d l m i₀)
  unfold available
  have j : Ioc 0 P.t₁ ∩ Icc (s-H) (s+H) =ᵐ[(volume : Measure ℝ)] Icc 0 P.t₁ ∩ Icc (s-H) (s+H) :=
    EventuallyEqSet.inter Ioc_ae_eq_Icc .rfl
  rw [←setIntegral_congr_set j,←setIntegral_congr_set j]
  apply setIntegral_congr_fun (measurableSet_Ioc.inter measurableSet_Icc)
  intro t ht
  have k : t ∈ available P.t₁ s H := ⟨Ioc_subset_Icc_self ht.1,ht.2⟩
  dsimp only
  rw [positive R h ht.1.1,(trajectory d l m R h rn i₀ k).2.2]

include d m rn i₀ in
theorem tail :
    (∫ u in rest P.t₁ s H, ‖B R h K s u‖) ≤ 128/R.c^2 * radius P.N f.Q := by
  have np := P.hN
  have qp := f.hQ
  have cp := R.hc
  have qv := R.hq
  have hp := d.short
  refine (exterior R h (inside d m d.date) hp (rest_meas ..)
    (sdiff_subset.trans (inside d m)) (fun _ h => far_rest h)).trans ?_
  rw [rn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail_price np qp hp d.long)
    (by positivity : 0 ≤ 128/R.c^2))
  have b := pow_le_pow_left₀ qp.le i₀.ql 2
  field_simp
  nlinarith

end
end CoulombR12.PhysicalClamp
