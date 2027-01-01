import CoulombR12.ForceSecant.Weighted

/-! Two contributions to the absolute comparison on the complement, summed before any asymptotic absorption. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForceSecant
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem n}
    {R s t a b C D γ β A : ℝ} {i j : Fin n}
    {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}
variable {U H : Finset (Fin n)} {J : Set ℝ}
open ForceDetails BulkDetails
variable {f : Fin n → Fin n} {W w L u q r : ℝ}

theorem total (p : IsPhysicalSystem B S ω s P) (np : 3 ≤ n) (lp : 2 ≤ probeLog n)
    (bp : 0 < β) (cp : 0 ≤ C) (ap : 0 < A) (a1 : A ≤ 1)
    (arm : bulkArmCondition P B.T A ⌊probeLog n⌋₊ C)
    (tree : bulkTreeCondition P B.T A (bulkK0 β))
    (ne : ∀ j, f j ≠ j)
    (mx : ∀ j k, k ≠ j → bulkWeight P B.T A j k ≤ bulkWeight P B.T A j (f j))
    (adm : IsBulkAdmissible (bulkStrongGraph P B.T A β) (bulkK0 β) i U)
    (ha : 0 ≤ a) (ab : a ≤ b) (bs : b ≤ s)
    (rp : 0 < R) (up : 0 ≤ u) (small : u ≤ R) (ls : ratio B β / probeLog n ≤ 1/4)
    (sh : ∀ j, ∀ t ∈ Icc a b, ‖P.x j t-S.Y j t ω‖ ≤ u + offset B P A β f j)
    (inv : ∀ j, i ≠ j → ∀ t ∈ Icc a b, (P.r i j t)⁻¹ ≤ Real.sqrt (bulkTraceConst B β)*
      Real.sqrt (A*n*probeLog n*bulkWeight P B.T A i j))
    (abs3 : (n:ℝ)⁻¹ * (∑ j, third P S ω i R (Icc a b) j) ≤ D*probeLog n*probeH n) :
    let M := (aside P B.T A β i U f (hits P S ω i R (Icc a b)))ᶜ
    (∑ j ∈ M, error P S ω i U R (Icc a b) j) ≤
      12*u*(D*probeLog n*probeH n) + 96 * charge B β C n := by
  intro M
  have l : Icc a b ⊆ Icc 0 s := Icc_subset_Icc ha bs
  have d := weighted p np lp bp cp ap a1 arm tree ne mx adm ha ab bs (hits P S ω i R (Icc a b))
  have y : ∀ j, 0 ≤ third P S ω i R (Icc a b) j := by
    intro j
    exact integral_nonneg (fun _ => inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ _) _))
  have h := Finset.sum_le_sum (s:=M) (fun j hj => single p np rp ap a1 l measurableSet_Icc adm
    (Finset.mem_compl.mp hj) (ne j) up small ls (sh j)
    (inv j (outside p adm (Finset.mem_compl.mp hj)).2.2.1.symm))
  refine h.trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (le_trans ?_ abs3) (by positivity))
    (mul_le_mul_of_nonneg_left (d.1.trans d.2) (by norm_num))
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun j _ _ => y j)) (by positivity)

end
end CoulombR12.ForceSecant
