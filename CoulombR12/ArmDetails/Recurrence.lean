import CoulombR3.Section1.BulkCombinatorics

/-! Elementary symmetric sums of clipped arm weights. The recurrence keeps the factorial in the ordered count. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ArmDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

set_option linter.unusedSectionVars false
variable {α : Type u} [DecidableEq α] {n k m K : ℕ}
    {B : VlasovBackground} {β A C : ℝ}
    {Ω : Type v} [MeasurableSpace Ω]

def elementary (s : Finset α) (w : α → ℝ) (k : ℕ) :=
  ∑ J ∈ s.powersetCard k, ∏ a ∈ J, w a

/-- Count a (k+1)-element set with one distinguished member by erasing the distinguished member. -/
theorem recurrence (s : Finset α) (w : α → ℝ) (k : ℕ) :
    ∑ J ∈ s.powersetCard k, (∏ a ∈ J, w a) * (∑ b ∈ s \ J, w b) =
      ((k:ℝ)+1) * elementary s w (k+1) := by
  have eq : ((k:ℝ)+1) * elementary s w (k+1) =
      ∑ J ∈ s.powersetCard (k+1), ∑ _ ∈ J, ∏ a ∈ J, w a := by
    unfold elementary
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J h => ?_
    simp [Finset.sum_const,(Finset.mem_powersetCard.mp h).2]
  rw [eq]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨insert p.2 p.1,p.2⟩)
    (fun p _ => ⟨p.1.erase p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨J,b⟩ h
    obtain ⟨⟨u,a⟩,l,r⟩ := (show (J ⊆ s ∧ J.card = k) ∧ b ∈ s ∧ b ∉ J by
      simpa only [Finset.mem_sigma,Finset.mem_powersetCard,Finset.mem_sdiff] using h)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset l u,by rw [Finset.card_insert_of_notMem r,a]⟩,Finset.mem_insert_self ..⟩
  · rintro ⟨J,b⟩ h
    obtain ⟨⟨u,a⟩,l⟩ := (show (J ⊆ s ∧ J.card = k+1) ∧ b ∈ J by
      simpa only [Finset.mem_sigma,Finset.mem_powersetCard] using h)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨(Finset.erase_subset ..).trans u,by rw [Finset.card_erase_of_mem l,a]; simp⟩,
      Finset.mem_sdiff.mpr ⟨u l,by simp⟩⟩
  · rintro ⟨J,b⟩ h
    have p : b ∉ J := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp h).2).2
    simp [Finset.erase_insert p]
  · rintro ⟨J,b⟩ h
    have p : b ∈ J := (Finset.mem_sigma.mp h).2
    simp [Finset.insert_erase p]
  rintro ⟨J,b⟩ h
  have p : b ∉ J := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp h).2).2
  simp [Finset.prod_insert p,mul_comm]

end
end CoulombR12.ArmDetails
