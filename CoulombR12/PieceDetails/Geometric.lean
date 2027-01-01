import CoulombR12.PieceDetails.Words

/-! A single root remainder and the geometric sum of all completed pieces. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PieceDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph

variable {V : Type*} {A B C D : Finset (Sym2 V)} {r x y : V} {g : ℕ}

variable {ι κ : Type*} {w : ι → ℝ}

theorem ordered_bound (hw : ∀ i, 0 ≤ w i)
    (lo hi : Finset ι) (small : ∑ i ∈ hi, w i < 1)
    (s : Finset κ) (f : κ → ι × List ι) (inj : Set.InjOn f ↑s)
    (first : ∀ x ∈ s, (f x).1 ∈ lo) (rest : ∀ x ∈ s, ∀ i ∈ (f x).2, i ∈ hi) :
    (∑ x ∈ s, (((f x).1::(f x).2).map w).prod) ≤
      (∑ i ∈ lo, w i) * ∑' n : ℕ, (∑ i ∈ hi, w i)^n := by
  let t := s.image f
  let u := t.image Prod.snd
  let P (p : ι × List ι) := w p.1 * (p.2.map w).prod
  have sub : t ⊆ lo ×ˢ u := by
    intro p hp
    refine Finset.mem_product.mpr ⟨?_,Finset.mem_image_of_mem _ hp⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact first x hx
  have a := words_le hw hi small u (by
    intro l hl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact rest x hx)
  calc
    _ = ∑ p ∈ t, P p := by
      rw [Finset.sum_image inj]
      rfl
    _ ≤ ∑ p ∈ lo ×ˢ u, P p :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ =>
        mul_nonneg (hw _) (val_nonneg hw _))
    _ = (∑ i ∈ lo, w i) * ∑ l ∈ u, (l.map w).prod := by
      rw [Finset.sum_product,Finset.sum_mul]
      simp only [P,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left a (Finset.sum_nonneg fun i _ => hw i)

theorem geometric {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : x ≤ a) (hb : y ≤ b) (small : b ≤ 1/2) :
    x*(∑' n : ℕ, y^n) ≤ (1+a)*(∑' n : ℕ, b^n) ∧
    (1+a)*(∑' n : ℕ, b^n) ≤ 2*(1+a) := by
  have ap := hx.trans ha
  have bp := hy.trans hb
  rw [tsum_geometric_of_lt_one hy (by linarith),tsum_geometric_of_lt_one bp (by linarith)]
  have h : 0 < 1-b := by linarith
  have h' : 0 < 1-y := by linarith
  constructor
  · exact mul_le_mul (by linarith) (by
      rw [←one_div,←one_div]
      exact one_div_le_one_div_of_le h (by linarith)) (by positivity) (by positivity)
  · rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀ h).mpr (by linarith)) (by positivity)

end
end CoulombR12.PieceDetails
