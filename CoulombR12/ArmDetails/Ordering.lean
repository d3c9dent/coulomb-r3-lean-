import CoulombR12.ArmDetails.Recurrence

/-! The ordered tuple lower bound including the positive part, without hypotheses on the family cardinality. -/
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

theorem ordering (s : Finset α) (w : α → ℝ) (h : ∀ i ∈ s, 0 ≤ w i)
    (u : ∀ i ∈ s, w i ≤ 1) (m : ℕ) :
    max ((∑ a ∈ s, w a)-(m:ℝ)) 0 ^ m ≤ (m.factorial:ℝ)*elementary s w m := by
  let d := max ((∑ a ∈ s, w a)-(m:ℝ)) 0
  have p : 0 ≤ d := le_max_right ..
  have lower {k : ℕ} (l : k ≤ m) {J : Finset α} (q : J ∈ s.powersetCard k) :
      d ≤ ∑ a ∈ s \ J, w a := by
    obtain ⟨b,c⟩ := Finset.mem_powersetCard.mp q
    have e : ∑ a ∈ J, w a ≤ m := calc
      _ ≤ ∑ _ ∈ J, (1:ℝ) := Finset.sum_le_sum fun a ha => u a (b ha)
      _ ≤ _ := by simp [c,l]
    refine max_le ?_ (Finset.sum_nonneg fun a ha => h a (Finset.mem_sdiff.mp ha).1)
    rw [←Finset.sum_sdiff b]
    linarith
  have step (k : ℕ) (l : k ≤ m) :
      elementary s w k * d ≤ ((k:ℝ)+1)*elementary s w (k+1) := by
    rw [←recurrence,elementary,Finset.sum_mul]
    exact Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_left (lower l hJ)
      (Finset.prod_nonneg fun a ha => h a ((Finset.mem_powersetCard.mp hJ).1 ha))
  suffices ∀ k ≤ m, d ^ k ≤ (k.factorial:ℝ)*elementary s w k from this m le_rfl
  intro k
  induction k with
  | zero => simp [elementary]
  | succ k ih =>
    intro l
    have e := Nat.le_of_succ_le l
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_right (ih e) p).trans ?_
    rw [mul_assoc,mul_comm ((k:ℝ)+1) _,mul_assoc]
    exact mul_le_mul_of_nonneg_left (step k e) (by positivity)

theorem elementary_le (w : Fin n → Fin n → ℝ)
    (u : ∀ i j, i ≠ j → 0 ≤ w i j) (i : Fin n)
    (σ : Finset (Arm n)) (a : IsArmFamily i σ) (m : ℕ) :
    elementary σ (fun z => min 1 (Arm.weight w i z)) m ≤ armSum w i m := by
  unfold elementary armSum
  refine le_trans (b:=∑ J ∈ σ.powersetCard m, ∏ z ∈ J, Arm.weight w i z) ?_ ?_
  · refine Finset.sum_le_sum fun J h => Finset.prod_le_prod₀ (fun z hz => ?_) (fun _ _ => min_le_right ..)
    exact le_min zero_le_one (armWeight_nonneg w u i z (a.1 z ((Finset.mem_powersetCard.mp h).1 hz)))
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro J h
    obtain ⟨e,l⟩ := Finset.mem_powersetCard.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,l.le,fun z hz => a.1 z (e hz),
      fun z hz r hr => a.2 z (e hz) r (e hr)⟩
  intro J h _
  exact Finset.prod_nonneg fun z hz => armWeight_nonneg w u i z ((Finset.mem_filter.mp h).2.2.1 z hz)

end
end CoulombR12.ArmDetails
