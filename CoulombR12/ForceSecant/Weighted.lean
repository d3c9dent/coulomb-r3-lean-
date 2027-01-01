import CoulombR12.ForceSecant.Entry

/-! Sum the physical inverse cubes over exactly the positive offsets, then use the two-edge row with the maximizer constraint. -/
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

theorem weighted (p : IsPhysicalSystem B S ω s P) (np : 3 ≤ n) (lp : 2 ≤ probeLog n)
    (bp : 0 < β) (cp : 0 ≤ C) (ap : 0 < A) (a1 : A ≤ 1)
    (arm : bulkArmCondition P B.T A ⌊probeLog n⌋₊ C)
    (tree : bulkTreeCondition P B.T A (bulkK0 β))
    (ne : ∀ j, f j ≠ j)
    (mx : ∀ j k, k ≠ j → bulkWeight P B.T A j k ≤ bulkWeight P B.T A j (f j))
    (adm : IsBulkAdmissible (bulkStrongGraph P B.T A β) (bulkK0 β) i U)
    (ha : 0 ≤ a) (ab : a ≤ b) (bs : b ≤ s) (H : Finset (Fin n)) :
    let M := (aside P B.T A β i U f H)ᶜ
    let w := bulkWeight P B.T A
    let d := offset B P A β f
    let sum := ∑ j ∈ M.filter (fun j => 0 < d j), w i j * w j (f j)
    (∑ j ∈ M, d j * P.D_int i j (Icc a b)) ≤ price B β n * sum ∧
      price B β n * sum ≤ charge B β C n := by
  intro M w d sum
  have nn := bulkWeight_nonneg_of_physical B S ω s P p ap np
  have pn := p.2.2.2.2.1
  have one : 1 < n := by omega
  have L := probeLog_pos one
  have ml : probeLog n ^ (-4:ℝ) ≤ 1 := by
    rw [Real.rpow_neg L.le,inv_le_one₀ (Real.rpow_pos_of_pos L _)]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  let T := M.filter (fun j => 0 < d j)
  have out (j : Fin n) (h : j ∈ T) :
      j ≠ i ∧ (n:ℝ)^β < w j (f j) ∧ f j ≠ i ∧ w i j * w j (f j) ≤ 1 := by
    obtain ⟨m,r⟩ := Finset.mem_filter.mp h
    have u := (outside p adm (f:=f) (H:=H) (Finset.mem_compl.mp m)).2.2
    have v : (n:ℝ)^β < w j (f j) := positive r
    exact ⟨u.1,v,(u.2 v).1,(u.2 v).2.le.trans ml⟩
  constructor
  · have reduce : (∑ j ∈ T, d j * P.D_int i j (Icc a b)) =
        ∑ j ∈ M, d j * P.D_int i j (Icc a b) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun j m h => ?_)
      have z : d j = 0 := le_antisymm
        (le_of_not_gt fun k => h (Finset.mem_filter.mpr ⟨m,k⟩)) (delta_nn _ _ _ _)
      exact mul_eq_zero_of_left z _
    unfold sum
    rw [←reduce, Finset.mul_sum]
    refine Finset.sum_le_sum fun j h => ?_
    obtain ⟨e,v,_⟩ := out j h
    exact entry one a1 (nn i j e.symm) v (bulk_D_int_le_bulkWeight p np ap i j e.symm ha ab bs)
  · have pos : 0 ≤ price B β n := by
      have h := prefactor_nn B β
      unfold price
      positivity
    have row := bulkTwoEdgeRowSum_bound P B.T A β C cp pn lp bp i f ne mx tree arm nn
    rw [pn] at row
    refine mul_le_mul_of_nonneg_left (le_trans ?_ row) pos
    have eq : sum = ∑ j ∈ T, min 1 (w i j*w j (f j)) :=
      Finset.sum_congr rfl (fun j h => (min_eq_right (out j h).2.2.2).symm)
    rw [eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j h _ =>
      le_min zero_le_one (mul_nonneg (nn i j (Finset.mem_filter.mp h).2.1.symm)
        (nn j (f j) (ne j).symm)))
    intro j h
    obtain ⟨e,a,b,_⟩ := out j h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,a,b⟩

end
end CoulombR12.ForceSecant
