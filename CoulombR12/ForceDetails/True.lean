import CoulombR12.ForceDetails.Forces

/-! Absolute impulse on the exceptional labels by a split at weight one, retaining the size of the set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForceDetails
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

theorem true_cost (p : IsPhysicalSystem B S ω s P) (np : 3 ≤ n) (lp : 2 ≤ probeLog n)
    (cp : 0 ≤ C) (ap : 0 < A) (a1 : A ≤ 1)
    (arm : bulkArmCondition P B.T A ⌊probeLog n⌋₊ C)
    (adm : IsBulkAdmissible (bulkStrongGraph P B.T A β) (bulkK0 β) i U)
    (l : J ⊆ Icc 0 b) (nb : 0 ≤ b) (bs : b ≤ s)
    (trace : ∀ j, i ≠ j → P.I_int i j (Icc 0 b) ≤
      bulkTraceConst B β * Real.sqrt (A * probeLog n * bulkWeight P B.T A i j / n))
    (H : Finset (Fin n)) :
    (∑ j ∈ H, ∫ t in J, ‖actual P i U j t‖) ≤
      bulkTraceConst B β * Real.sqrt (probeLog n / n) *
      (Real.sqrt (H.card * (Real.exp (2*C)*probeLog n)) +
        (Real.exp (2*C)*probeLog n) * (n:ℝ)^(β/2)) := by
  rw [actual_sum]
  let w := bulkWeight P B.T A i
  let M := H.filter (fun j => j ∉ U ∧ j ≠ i)
  have PN := p.2.2.2.2.1
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have L : 0 < probeLog n := by linarith
  have tp := bulkTraceConst_pos B β
  have z := bulkWeight_nonneg_of_physical B S ω s P p ap np
  have nn : ∀ j ∈ M, 0 ≤ w j := fun j h => z i j (Finset.mem_filter.mp h).2.2.symm
  have small : ∀ j ∈ M, w j ≤ (n:ℝ)^β := by
    intro j h
    obtain ⟨_,hj,e⟩ := Finset.mem_filter.mp h
    exact le_of_not_gt fun c => hj (adm.2.1 j ⟨e.symm,by rwa [PN]⟩)
  have tr : ∀ j ∈ M, P.I_int i j J ≤
      bulkTraceConst B β * Real.sqrt (A * probeLog n * w j / n) := by
    intro j h
    have e := (Finset.mem_filter.mp h).2.2.symm
    exact (P.I_int_mono_of_subset i j l
      (integrableOn_inv_bulkR_Icc p e nb bs)).trans (trace j e)
  have sub : M ⊆ Finset.univ.erase i := fun j h =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp h).2.2,Finset.mem_univ _⟩
  have row : ∑ j ∈ M, min 1 (w j) ≤ Real.exp (2*C)*probeLog n := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg sub ?_).trans
      (bulkRowSum_bound P B.T A C cp PN lp i arm z)
    exact fun j h _ => le_min zero_le_one (z i j (Finset.mem_erase.mp h).1.symm)
  have row₀ : 0 ≤ ∑ j ∈ M, min 1 (w j) :=
    Finset.sum_nonneg fun j h => le_min zero_le_one (nn j h)
  have card : M.card ≤ H.card := Finset.card_le_card (Finset.filter_subset _ _)
  have aL : A*probeLog n ≤ probeLog n := mul_le_of_le_one_left L.le a1
  refine (sum_trace_bound M w (fun j => P.I_int i j J) ap.le L.le pn tp.le nn small tr).trans ?_
  gcongr

end
end CoulombR12.ForceDetails
