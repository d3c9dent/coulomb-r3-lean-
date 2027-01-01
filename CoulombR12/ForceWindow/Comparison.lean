import CoulombR12.ForceWindow.Inside

/-! One comparison for both force estimates. The constant is independent of the candidate coefficient F. -/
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

theorem away (p : IsPhysicalSystem B S ω s P) (z : Prepared B β γ C D F n)
    (bp : 0 < β) (cp : 0 ≤ C) (ap : 0 < A) (a1 : A ≤ 1)
    (arm : bulkArmCondition P B.T A ⌊probeLog n⌋₊ C)
    (tree : bulkTreeCondition P B.T A (bulkK0 β))
    (ne : ∀ j, f j ≠ j)
    (mx : ∀ j k, k ≠ j → bulkWeight P B.T A j k ≤ bulkWeight P B.T A j (f j))
    (adm : IsBulkAdmissible (bulkStrongGraph P B.T A β) (bulkK0 β) i U)
    (ha : 0 ≤ a) (ab : a ≤ b) (bs : b ≤ s) (len : b-a ≤ probeH n)
    (low : (n:ℝ)^(-(1/2:ℝ)+γ) ≤ R)
    (win : probeWindowBounds B (P.x i) (P.v i) (fun j t => S.Y j t ω)
      (fun j t => S.U j t ω) R b D)
    (fp : 0 < F)
    (sh : ∀ j, ∀ t ∈ Icc a b,
      ‖P.x j t-S.Y j t ω‖ ≤ coefficient B F n * R + offset B P A β f j)
    (inv : ∀ j, i ≠ j → ∀ t ∈ Icc a b, (P.r i j t)⁻¹ ≤ Real.sqrt (bulkTraceConst B β)*
      Real.sqrt (A*n*probeLog n*bulkWeight P B.T A i j)) :
    let M := aside P B.T A β i U f (hits P S ω i R (Icc a b))
    (∑ j ∈ Mᶜ, error P S ω i U R (Icc a b) j) ≤
      (1+1)*R*probeLog n*Real.sqrt (probeH n) := by
  intro M
  have np := z.size
  have one : 1 < n := by omega
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have rp := (Real.rpow_pos_of_pos pn _).trans_le low
  have l := probeLog_pos one
  have h := probeH_pos one
  have k := (window (show 1 ≤ probeLog n from (by norm_num : (1:ℝ) ≤ 2).trans z.log)).2.2.1
  have abs3 := (win (Icc a b) ⟨a,b,ha,ab,le_rfl,len,rfl⟩).2.2.1
  have pos : 0 ≤ coefficient B F n := by unfold coefficient; positivity
  have x := total p np z.log bp cp ap a1 arm tree ne mx adm ha ab bs rp
    (mul_nonneg pos rp.le) (mul_le_of_le_one_left rp.le z.shift) z.ratio_small sh inv abs3
  refine x.trans ?_
  have e : 12*(coefficient B F n * R)*(D*probeLog n*probeH n) ≤
      R*probeLog n*Real.sqrt (probeH n) := by
    calc
      _ = (12*coefficient B F n*D)*(R*probeLog n*probeH n) := by ring
      _ ≤ R*probeLog n*probeH n := mul_le_of_le_one_left (by positivity) z.first
      _ ≤ _ := by gcongr
  linarith [z.second R low]

theorem comparison (p : IsPhysicalSystem B S ω s P) (z : Prepared B β γ C D F n)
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
      bulkTraceConst B β * Real.sqrt (A * probeLog n * bulkWeight P B.T A i j / n))
    (fp : 0 < F)
    (sh : ∀ j, ∀ t ∈ Icc a b,
      ‖P.x j t-S.Y j t ω‖ ≤ coefficient B F n * R + offset B P A β f j)
    (inv : ∀ j, i ≠ j → ∀ t ∈ Icc a b, (P.r i j t)⁻¹ ≤ Real.sqrt (bulkTraceConst B β)*
      Real.sqrt (A*n*probeLog n*bulkWeight P B.T A i j)) :
    (∑ j, error P S ω i U R (Icc a b) j) ≤
      ForceScale.constant B β C D * R * probeLog n * Real.sqrt (probeH n) := by
  let M := aside P B.T A β i U f (hits P S ω i R (Icc a b))
  rw [← Finset.sum_add_sum_compl M,ForceScale.constant,add_mul,add_mul,add_mul]
  exact add_le_add (inside p z bp cp dp ap a1 arm tree ne mx adm ha ab bs len low win single trace).2
    (away p z bp cp ap a1 arm tree ne mx adm ha ab bs len low win fp sh inv)

end
end CoulombR12.ForceWindow
