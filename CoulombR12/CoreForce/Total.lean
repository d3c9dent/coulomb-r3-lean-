import CoulombR12.CoreForce.Half

/-! Sum the two observed halves and the true tail before applying the force selector. -/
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

include d l m in
lemma central :
    (∫ u in Icc 0 P.t₁ ∩ Icc (s-width P.N) (s+width P.N), discrepancy P e K s u)
      ≤ 2*(inner cal C₇*G) := by
  let a := max 0 (s-width P.N)
  let b := min P.t₁ (s+width P.N)
  have w := width_pos P.hN
  have h : a ≤ s := max_le d.date.1 (sub_le_self _ w.le)
  have j : s ≤ b := le_min d.date.2 (le_add_of_nonneg_right w.le)
  have ha : a ∈ Icc 0 P.t₁ := ⟨le_max_left ..,h.trans d.date.2⟩
  have hb : b ∈ Icc 0 P.t₁ := ⟨d.date.1.trans j,min_le_left ..⟩
  have r := half d l m ha (abs_le.mpr ⟨by linarith [show s-width P.N ≤ a from le_max_right ..],
    by linarith⟩)
  have u := half d l m hb (abs_le.mpr ⟨by linarith,
    by linarith [show b ≤ s+width P.N from min_le_right ..]⟩)
  rw [min_eq_right h,max_eq_left h] at r
  rw [min_eq_left j,max_eq_right j] at u
  rw [Icc_inter_Icc]
  change (∫ x in Icc a b, discrepancy P e K s x) ≤ _
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (h.trans j),
    ←intervalIntegral.integral_add_adjacent_intervals
      ((int d m).mono_set (uIcc_subset_Icc ha d.date)).intervalIntegrable
      ((int d m).mono_set (uIcc_subset_Icc d.date hb)).intervalIntegrable,two_mul]
  exact add_le_add r u

include d l m ss in
theorem total :
    distance P.t₁ (bulkPairForce P e.left e.right) (strike P.N K s (width P.N)) ≤
      bill cal C₇ G P.N f.Q := by
  let I := Icc (s-width P.N) (s+width P.N)
  have u : (∫ x in Icc 0 P.t₁ \ I, discrepancy P e K s x) =
      mass P e.left e.right (Icc 0 P.t₁ \ I) := by
    apply setIntegral_congr_fun (measurableSet_Icc.diff measurableSet_Icc)
    intro x hx
    dsimp only [discrepancy,strike]
    rw [indicator_of_notMem hx.2,sub_zero,pair_norm]
  have p := u.trans_le (tail_le d ss)
  have y := central d l m
  have j := setIntegral_sdiff (measurableSet_Icc.inter (show MeasurableSet I from measurableSet_Icc))
    (int d m) inter_subset_left
  rw [show Icc 0 P.t₁ \ (Icc 0 P.t₁ ∩ I) = Icc 0 P.t₁ \ I by ext; simp] at j
  rw [j] at p
  exact (sub_le_iff_le_add'.mp p).trans (add_le_add y le_rfl)

include d l m ss in
lemma affordable (paid : Repeat.impulse P.N P.t₁ (Repeat.radius e) + bill cal C₇ G P.N f.Q ≤ M) :
    spent (strike P.N K s (width P.N)) P.t₁ ≤ M := by
  have i := (SignedFlight.pair_cont d.actual e.left e.right).integrableOn_compact
    (μ:=volume) isCompact_Icc
  have j := (strike_int m.total P.N s (width P.N)).mono_set
    (Icc_subset_Icc_right d.actual.stop)
  exact (Prescribed.spent_le i j).trans ((add_le_add (spent_eq e).le (total d l m ss)).trans paid)

end
end CoulombR12.CoreForce
