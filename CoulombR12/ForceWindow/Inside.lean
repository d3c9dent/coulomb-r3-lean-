import CoulombR12.ForceScale.Prepared
import CoulombR12.ForceDetails.Sample

/-! All exceptional labels together. The set and both partial costs retain the R12 scales. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForceWindow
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
open ForceSecant
open ForceScale
variable {F σ : ℝ}

theorem inside (p : IsPhysicalSystem B S ω s P) (z : Prepared B β γ C D F n)
    (bp : 0 < β) (cp : 0 ≤ C) (dp : 0 < D) (ap : 0 < A) (a1 : A ≤ 1)
    (arm : bulkArmCondition P B.T A ⌊probeLog n⌋₊ C)
    (tree : bulkTreeCondition P B.T A (bulkK0 β))
    (ne : ∀ j, f j ≠ j)
    (mx : ∀ j k, k ≠ j → bulkWeight P B.T A j k ≤ bulkWeight P B.T A j (f j))
    (adm : IsBulkAdmissible (bulkStrongGraph P B.T A β) (bulkK0 β) i U)
    (ha : 0 ≤ a) (ab : a ≤ b) (bs : b ≤ s) (len : b-a ≤ probeH n)
    (low : (n:ℝ)^(-(1/2:ℝ)+γ) ≤ R)
    (win : probeWindowBounds B (P.x i) (P.v i) (fun j t => S.Y j t ω)
      (fun j t => S.U j t ω) R b D)
    (single : probeSingleBounds (P.x i) (P.v i) (fun j t => S.Y j t ω)
      (fun j t => S.U j t ω) R b D)
    (trace : ∀ j, i ≠ j → P.I_int i j (Icc 0 b) ≤
      bulkTraceConst B β * Real.sqrt (A * probeLog n * bulkWeight P B.T A i j / n)) :
    let M := aside P B.T A β i U f (hits P S ω i R (Icc a b))
    (M.card:ℝ) ≤ (D+1)*n*R^2*probeH n ∧
    (∑ j ∈ M, error P S ω i U R (Icc a b) j) ≤
      (cost B β C D + (D+1)*D)*R*probeLog n*Real.sqrt (probeH n) := by
  intro M
  have np := z.size
  have one : 1 < n := by omega
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have rp := (Real.rpow_pos_of_pos pn _).trans_le low
  have l : Icc a b ⊆ Icc 0 b := Icc_subset_Icc ha le_rfl
  have inc := (win (Icc a b) ⟨a,b,ha,ab,le_rfl,len,rfl⟩).1
  have m : (M.card:ℝ) ≤ (D+1)*n*R^2*probeH n := by
    have h := cardinality p np z.log bp cp ap arm tree f ne mx adm inc
    change (M.card:ℝ) ≤ _ at h
    linarith [z.card R low]
  refine ⟨m,?_⟩
  have t := (true_cost p np z.log cp ap a1 arm adm l (ha.trans ab) bs trace M).trans
    (cost_bound rp one dp.le m (z.strong R low))
  obtain ⟨g,r⟩ := sample p rp one l bs measurableSet_Icc single m dp.le
  have k := (window (show 1 ≤ probeLog n from (by norm_num : (1:ℝ) ≤ 2).trans z.log)).2.2.1
  have lp := probeLog_pos one
  refine (Finset.sum_le_sum (s:=M) (fun j _ =>
    (triangles p rp (l.trans (Icc_subset_Icc_right bs)) measurableSet_Icc i U j).1)).trans ?_
  rw [Finset.sum_add_distrib]
  calc
    _ ≤ cost B β C D*R*probeLog n*Real.sqrt (probeH n) + (D+1)*D*R*probeLog n*probeH n :=
      add_le_add t (g.trans r)
    _ ≤ cost B β C D*R*probeLog n*Real.sqrt (probeH n) +
        (D+1)*D*R*probeLog n*Real.sqrt (probeH n) := by gcongr
    _ = _ := by ring

end
end CoulombR12.ForceWindow
