import CoulombR3.Section2.Terminal

/-! The three-incidence formula for the allocation after two prunings. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.StampDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type*} [DecidableEq V] {s : Finset V} {a b c : V} {t : V → ℝ}

/-- Extract three ordered incidences even when stamps coincide. -/
lemma ordered (s : Finset V) (t : V → ℝ) (h : 3 ≤ s.card) :
    ∃ a b c, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      t a ≤ t b ∧ t b ≤ t c := by
  obtain ⟨a,ha,la⟩ := Finset.exists_min_image s t (Finset.card_pos.mp (by omega))
  have ca := Finset.card_erase_of_mem ha
  obtain ⟨c,hc,lc⟩ := Finset.exists_max_image (s.erase a) t (Finset.card_pos.mp (by omega))
  have cc := Finset.card_erase_of_mem hc
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < ((s.erase a).erase c).card by omega)
  obtain ⟨bc,ba⟩ := Finset.mem_erase.mp hb
  obtain ⟨ab,bs⟩ := Finset.mem_erase.mp ba
  obtain ⟨ac,cs⟩ := Finset.mem_erase.mp hc
  exact ⟨a,b,c,ha,bs,cs,ab.symm,ac.symm,bc,la b bs,lc b ba⟩

/-- The three exceptional amounts and unit mass at every other incidence. -/
def share (t : V → ℝ) (a b c w : V) : ℝ :=
  if w = a then t b-t a else if w = b then 0 else if w = c then 1-(t b-t a) else 1

lemma amounts (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    share t a b c a = t b - t a ∧ share t a b c b = 0 ∧
    share t a b c c = 1-(t b-t a) := by
  simp [share,ab.symm,ac.symm,bc.symm]

lemma unit (w : V) (l : t a ≤ t b) (ha : 0 ≤ t a) (hb : t b ≤ 1) :
    0 ≤ share t a b c w ∧ share t a b c w ≤ 1 := by
  unfold share
  split_ifs <;> constructor <;> linarith

lemma total (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    ∑ w ∈ s, share t a b c w = (s.card:ℝ)-2 := by
  let D : Finset V := {a,b,c}
  have sub : D ⊆ s := by
    intro w hw
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl <;> assumption
  obtain ⟨xa,xb,xc⟩ := amounts (t:=t) ab ac bc
  have h : ∑ w ∈ s, (1-share t a b c w) = 2 := by
    rw [←Finset.sum_subset sub]
    · simp [D,ab,ac,bc,xa,xb,xc]
      ring
    · intro w _ hw
      simp only [D,Finset.mem_insert,Finset.mem_singleton,not_or] at hw
      simp [share, hw.1,hw.2.1,hw.2.2]
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  linarith

end
end CoulombR12.StampDetails
