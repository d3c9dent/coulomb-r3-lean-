import CoulombR12.SelectedMass.Term
import CoulombR3.Section2.DominantBoundary

/-! Return to total mass, eliminate zero-weight graphs and impose the two simultaneous extension estimates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.SelectedMass
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph
set_option synthInstance.maxSize 8192
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "𝓗" => ConnStampedSubgraph G (Fin m)

theorem retained (F : Finset (Sym2 V)) (A : G.Subgraph) (R : ℕ) (a : ℕ → ℝ)
    (W : 𝓗 → ℝ) (ha : ∀ i, 0 ≤ a i) (hw : ∀ H, 0 ≤ W H)
    (good keep : 𝓗 → Prop) [DecidablePred good] [DecidablePred keep]
    (hk : ∀ H, good H → keep H)
    (p : 𝓗 → ℝ) (hp : ∀ H, 0 ≤ p H)
    (half : 1/2 ≤ ∑ H, if good H then selectionMass F A R a W H * p H else 0) :
    0 < ∑ H, term F A R a W H ∧
      (∑ H, term F A R a W H) / 2 ≤
        ∑ H, if 0 < term F A R a W H ∧ keep H then term F A R a W H * p H else 0 := by
  have pos (H) : 0 ≤ term F A R a W H := by
    unfold term
    split
    · exact mul_nonneg (ha _) (hw _)
    · exact le_rfl
  simp_rw [normalized] at half
  have z : 0 < ∑ H, term F A R a W H := by
    apply lt_of_le_of_ne (Finset.sum_nonneg fun H _ => pos H)
    intro e
    simp only [← e,div_zero,zero_mul,ite_self,Finset.sum_const_zero] at half
    norm_num at half
  refine ⟨z,?_⟩
  have b := mul_le_mul_of_nonneg_right half z.le
  rw [Finset.sum_mul,one_div,inv_mul_eq_div] at b
  refine b.trans (Finset.sum_le_sum fun H _ => ?_)
  by_cases t : 0 < term F A R a W H
  · by_cases h : good H
    · rw [ite_eq_left h,ite_eq_left (And.intro t (hk _ h)),mul_right_comm,div_mul_cancel₀ _ z.ne']
    · rw [ite_eq_right h,zero_mul]
      split
      · exact mul_nonneg t.le (hp _)
      · exact le_rfl
  · have e := le_antisymm (le_of_not_gt t) (pos H)
    simp [e]

theorem extensions {N ε α : ℝ} (hn : 1 < N) (he : 0 < ε) (ha : 0 < α)
    {r : ℕ} (hr : α*r < 1) (t : ℕ → ℝ) (i j : ℕ) (hj : j ≤ r)
    (x : ℝ) :
    x ≤ cutoff29 N α ε t i j ↔
      x ≤ N^(ε-α*j) ∧ (t (i+j) ≤ -60 → x ≤ N^(-20:ℝ)) := by
  constructor
  · intro hx
    obtain ⟨u,v⟩ := cutoff_le29 hn he ha hr t i j hj
    exact ⟨hx.trans u,fun k => hx.trans (v k)⟩
  · rintro ⟨a,b⟩
    unfold cutoff29
    split
    · exact b (by assumption)
    · exact a

end
end CoulombR12.SelectedMass
