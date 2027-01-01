import CoulombR12.Passages.Cells

/-! Multiplicative propagation on a fixed cover, with arbitrary start and either direction. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restore
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages
variable {f : ℝ → ℝ} {A ℓ τ s t σ : ℝ}

theorem chain (lp : 0 < ℓ) (aa : 1 ≤ A)
    (fn : ∀ x ∈ Icc 0 τ, 0 ≤ f x)
    (step : ∀ k : ℕ, ∀ x ∈ Icc 0 τ ∩ block ℓ k, ∀ y ∈ Icc 0 τ ∩ block ℓ k,
      f y ≤ A * f x)
    (k : ℕ) (hs : s ∈ Icc 0 τ) (ht : t ∈ Icc 0 τ)
    (x : s ≤ k*ℓ) (y : t ≤ k*ℓ) : f t ≤ A^k * f s := by
  have an := zero_le_one.trans aa
  induction k generalizing s t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at x y
    rw [pow_zero,one_mul,x.antisymm hs.1,y.antisymm ht.1]
  | succ k ih =>
    rw [Nat.cast_succ] at x y
    let z := (k : ℝ) * ℓ
    have zn : 0 ≤ z := by unfold z; positivity
    have zb : z ∈ block ℓ k := ⟨le_rfl,by unfold z; linarith⟩
    rw [pow_succ',mul_assoc]
    rcases le_total s z with l|l <;> rcases le_total t z with r|r
    · exact (ih hs ht l r).trans (le_mul_of_one_le_left
        (mul_nonneg (by positivity) (fn s hs)) aa)
    · have hz : z ∈ Icc 0 τ := ⟨zn,r.trans ht.2⟩
      exact (step k z ⟨hz,zb⟩ t ⟨ht,r,y⟩).trans
        (mul_le_mul_of_nonneg_left (ih hs hz l le_rfl) an)
    · have hz : z ∈ Icc 0 τ := ⟨zn,l.trans hs.2⟩
      rw [mul_left_comm]
      exact (ih hz ht le_rfl r).trans (mul_le_mul_of_nonneg_left
        (step k s ⟨hs,l,x⟩ z ⟨hz,zb⟩) (by positivity))
    · exact (step k s ⟨hs,l,x⟩ t ⟨ht,r,y⟩).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (fn s hs) (one_le_pow₀ aa)) an)

theorem all_cells (lp : 0 < ℓ) (d : τ ≤ σ) (aa : 1 ≤ A)
    (fn : ∀ x ∈ Icc 0 τ, 0 ≤ f x)
    (step : ∀ k : ℕ, ∀ x ∈ Icc 0 τ ∩ block ℓ k, ∀ y ∈ Icc 0 τ ∩ block ℓ k,
      f y ≤ A * f x)
    (hs : s ∈ Icc 0 τ) (ht : t ∈ Icc 0 τ) : f t ≤ A^(count σ ℓ) * f s := by
  have b : τ ≤ (count σ ℓ:ℝ)*ℓ := d.trans ((div_le_iff₀ lp).mp
    ((Nat.le_ceil _).trans (by unfold count; exact_mod_cast Nat.le_add_right _ 2)))
  exact chain lp aa fn step _ hs ht (hs.2.trans b) (ht.2.trans b)

end
end CoulombR12.Restore
