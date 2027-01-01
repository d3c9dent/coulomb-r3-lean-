import CoulombR12.CoreForce.Tail
import CoulombR12.Prescribed.Recipe

/-! Comparison on either observed half of the inner Kepler trajectory. -/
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

open Prescribed (Recipe strike strike_int)

def bill (cal : Calibration B) (C₇ G N Q : ℝ) :=
  2*(inner cal C₇ * G) + tail cal C₇ N Q

lemma pair_norm (e : LocalEdge P) (t : ℝ) :
    ‖bulkPairForce P e.left e.right t‖ = (P.N * P.r e.left e.right t ^ 2)⁻¹ := by
  rw [bulkPairForce,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr P.hN.le),norm_coulombK,mul_inv]
  rfl

lemma spent_eq (e : LocalEdge P) :
    spent (bulkPairForce P e.left e.right) P.t₁ =
      Repeat.impulse P.N P.t₁ (Repeat.radius e) := by
  unfold spent
  simp_rw [pair_norm]
  rfl

def discrepancy (P : GroupSystem n) (e : LocalEdge P) (K : KeplerSolution) (s t : ℝ) :=
  ‖bulkPairForce P e.left e.right t - strike P.N K s (width P.N) t‖

include d l m in
lemma half (hb : b ∈ Icc 0 P.t₁) (small : |b-s| ≤ width P.N) :
    (∫ u in min s b..max s b, discrepancy P e K s u) ≤ inner cal C₇ * G := by
  have a := (CoreEstimate.close d l m hb (small.trans (short d))).2
  have y : (∫ u in min s b..max s b, ‖impulseError P e.left e.right K u‖) =
      2*(∫ u in min s b..max s b, discrepancy P e K s u) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (min_le_max ..)] at hu
    have b := JumpArc.center s (show u ∈ uIcc s b from hu)
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)] at b
    have k : u ∈ Icc (s-width P.N) (s+width P.N) := by
      obtain ⟨j,v⟩ := abs_le.mp (b.trans small)
      constructor <;> linarith
    dsimp only [discrepancy,strike]
    rw [indicator_of_mem k,bulkPairForce,←smul_sub,impulseError,div_eq_mul_inv,
      ← smul_smul,norm_smul (2:ℝ),Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [a,y]

include d m in
lemma int : IntegrableOn (discrepancy P e K s) (Icc 0 P.t₁) :=
  (((SignedFlight.pair_cont d.actual e.left e.right).integrableOn_compact isCompact_Icc).sub
    ((strike_int m.total P.N s (width P.N)).mono_set
      (Icc_subset_Icc_right d.actual.stop))).norm

end
end CoulombR12.CoreForce
