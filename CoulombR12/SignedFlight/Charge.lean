import CoulombR12.SignedFlight.Leg

/-! The primitive of the residual force keeps the individual external error separate from the pair impulse. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SignedFlight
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
attribute [local irreducible] Density.move

def Side (e : LocalEdge P) (i j : Fin n) :=
  (i = e.left ∧ j = e.right) ∨ (i = e.right ∧ j = e.left)

lemma Side.ne (a : Side e i j) : i ≠ j := by
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e.property.2.2
  exact e.property.2.2.symm

lemma g_le (ph : Actual B P) (r : Side e i j) (sig : signal B e P.t₁ ≤ G)
    (ht : t ∈ Icc 0 P.t₁) : ‖g B P i j t‖ ≤ G := by
  obtain ⟨_,_,_,_,_,sys⟩ := ph.sys
  have k := (signal_le sys e ph.ph.nn le_rfl).mp sig t ht t ht
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (le_add_of_nonneg_right (norm_nonneg _)).trans k
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans k

lemma pair_cont (ph : Actual B P) (i j : Fin n) :
    ContinuousOn (bulkPairForce P i j) (Icc 0 P.t₁) := by
  have a := Restoration.one_cont ph.ph i j
  unfold Restoration.single Restoration.edgeX at a
  unfold bulkPairForce
  rwa [ph.ph.size]

lemma gap (ph : Actual B P) (r : Side e i j) (sig : signal B e P.t₁ ≤ G)
    (hs : s ∈ Icc 0 P.t₁) (ht : t ∈ Icc 0 P.t₁) :
    ‖(∫ w in s..t, charge B P i w) - ∫ w in s..t, bulkPairForce P i j w‖ ≤ 2*G := by
  have a := g_le ph r sig hs
  have b := g_le ph r sig ht
  have sub := uIcc_subset_Icc hs ht
  obtain ⟨_,_,_,_,_,sys⟩ := ph.sys
  have e := sys.2.2.2.1
  have one := continuousOn_bulkRemainderIntegrand sys i {j}
  rw [←e] at one
  have q (u : ℝ) : charge B P i u = bulkRemainderIntegrand B P i {j} u +
      bulkPairForce P i j u := by
    simpa only [charge,Finset.notMem_empty,not_false_eq_true,Finset.filter_true,
      Finset.sum_singleton] using bulkRemainderIntegrand_eq_add_of_subset B P i
        (Finset.empty_subset {j}) (by simpa using r.ne) u
  simp_rw [q]
  rw [intervalIntegral.integral_add (one.mono sub).intervalIntegrable
    ((pair_cont ph i j).mono sub).intervalIntegrable,add_sub_cancel_right]
  have l : (∫ w in s..t, bulkRemainderIntegrand B P i {j} w) =
      g B P i j t-g B P i j s := by
    have z : (0:ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl,ph.ph.nn⟩
    exact (intervalIntegral.integral_interval_sub_left
      ((one.mono (uIcc_subset_Icc z ht)).intervalIntegrable)
      ((one.mono (uIcc_subset_Icc z hs)).intervalIntegrable)).symm
  rw [l,two_mul]
  exact (norm_sub_le ..).trans (add_le_add b a)

def mass (P : GroupSystem n) (i j : Fin n) (E : Set ℝ) :=
  ∫ u in E, (P.N * P.r i j u^2)⁻¹

lemma apply_mass (ph : Actual B P) (r : Side e i j) (sig : signal B e P.t₁ ≤ G)
    (hs : s ∈ Icc 0 P.t₁) (ht : t ∈ Icc 0 P.t₁) :
    ‖∫ w in s..t, charge B P i w‖ ≤ 2*G + mass P e.left e.right (uIcc s t) := by
  apply (norm_le_norm_sub_add _ (∫ w in s..t, bulkPairForce P i j w)).trans
  apply add_le_add (gap ph r sig hs ht)
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  rw [uIoc,← integral_Icc_eq_integral_Ioc]
  apply le_of_eq
  apply setIntegral_congr_fun measurableSet_Icc
  intro w _
  change ‖bulkPairForce P i j w‖ = (P.N * P.r e.left e.right w^2)⁻¹
  rw [bulkPairForce,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr P.hN.le),norm_coulombK,mul_inv]
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  rw [norm_sub_rev]
  rfl

end
end CoulombR12.SignedFlight
