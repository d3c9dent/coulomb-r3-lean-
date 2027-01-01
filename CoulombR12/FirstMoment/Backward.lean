import CoulombR12.FirstMoment.Forward

/-! Arbitrary-length first moment estimate in the reverse direction. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.FirstMoment
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval

/-- Apply the forward estimate after reflection about the launch time. -/
theorem backward {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {t₀ a C E₀ : ℝ} (hta : t₀ ≤ a) (hC : 0 ≤ C) (hE₀ : 0 ≤ E₀)
    {x v g F : ℝ → E} {b_wt : ℝ → ℝ}
    (hv_int : IntervalIntegrable v volume t₀ a)
    (hF_int : IntervalIntegrable F volume t₀ a)
    (hb_int : IntervalIntegrable b_wt volume t₀ a)
    (hb_nn : ∀ t ∈ Icc t₀ a, 0 ≤ b_wt t)
    (hx_eq : ∀ s ∈ Icc t₀ a, ∀ t ∈ Icc t₀ a, x t - x s = ∫ u in s..t, v u)
    (hv_eq : ∀ t ∈ Icc t₀ a, v t = v a + (g t - g a) + ∫ u in a..t, F u)
    (hF_le : ∀ t ∈ Icc t₀ a, ‖F t‖ ≤ b_wt t * ‖x t‖)
    (hE₀_bound : ∀ t ∈ Icc t₀ a, ‖v a‖ + ‖g t - g a‖ ≤ E₀) :
    let B : ℝ := ∫ t in t₀..a, b_wt t
    ((∫ t in t₀..a, |t - a| * b_wt t ≤ C) →
      (∀ t ∈ Icc t₀ a, ‖v t‖ ≤ (1 + C * Real.exp C) * E₀ + Real.exp C * B * ‖x a‖) ∧
      (∫ t in t₀..a, ‖F t‖ ≤ C * Real.exp C * E₀ + Real.exp C * B * ‖x a‖)) := by
  intro B
  let b : ℝ := 2 * a - t₀
  have hab : a ≤ b := by unfold b; linarith
  let x' : ℝ → E := fun τ => x (2 * a - τ)
  let v' : ℝ → E := fun τ => -v (2 * a - τ)
  let g' : ℝ → E := fun τ => -g (2 * a - τ)
  let F' : ℝ → E := fun τ => F (2 * a - τ)
  let b' : ℝ → ℝ := fun τ => b_wt (2 * a - τ)
  have hmap : ∀ τ ∈ Icc a b, 2 * a - τ ∈ Icc t₀ a := fun τ hτ =>
    ⟨by unfold b at hτ; linarith [hτ.2], by linarith [hτ.1]⟩
  have hv'_int : IntervalIntegrable v' volume a b := by
    have h := (hv_int.comp_sub_left (2 * a)).neg
    have h2 : 2 * a - a = a := by ring
    rw [h2] at h
    exact h.symm
  have hF'_int : IntervalIntegrable F' volume a b := by
    have h := hF_int.comp_sub_left (2 * a)
    have h2 : 2 * a - a = a := by ring
    rw [h2] at h
    exact h.symm
  have hb'_int : IntervalIntegrable b' volume a b := by
    have h := hb_int.comp_sub_left (2 * a)
    have h2 : 2 * a - a = a := by ring
    rw [h2] at h
    exact h.symm
  have hB_eq : ∫ τ in a..b, b' τ = B := by
    have h := intervalIntegral.integral_comp_sub_left b_wt (2 * a) (a := a) (b := b)
    have h1 : 2 * a - b = t₀ := by unfold b; ring
    have h2 : 2 * a - a = a := by ring
    rw [h1, h2] at h
    exact h
  have hF_eq_int : ∫ τ in a..b, ‖F' τ‖ = ∫ t in t₀..a, ‖F t‖ := by
    have h := intervalIntegral.integral_comp_sub_left (fun t => ‖F t‖) (2 * a) (a := a) (b := b)
    have h1 : 2 * a - b = t₀ := by unfold b; ring
    have h2 : 2 * a - a = a := by ring
    rw [h1, h2] at h
    exact h
  have hfwd := forward (x := x') (v := v') (g := g') (F := F') (b_wt := b')
    hab hC hE₀ hv'_int hF'_int hb'_int
    (fun τ hτ => hb_nn (2 * a - τ) (hmap τ hτ))
    (fun s hs t ht => by
      have h1 := hx_eq (2 * a - s) (hmap s hs) (2 * a - t) (hmap t ht)
      have h2 := intervalIntegral.integral_comp_sub_left v (2 * a) (a := s) (b := t)
      rw [intervalIntegral.integral_symm (2 * a - s) (2 * a - t)] at h2
      have h3 : ∫ u in s..t, -v (2 * a - u) = -(∫ u in s..t, v (2 * a - u)) :=
        intervalIntegral.integral_neg
      simp only [x', v', h1, h3, h2, neg_neg])
    (fun t ht => by
      have h1 := hv_eq (2 * a - t) (hmap t ht)
      have h2 := intervalIntegral.integral_comp_sub_left F (2 * a) (a := a) (b := t)
      have h3 : 2 * a - a = a := by ring
      rw [h3, intervalIntegral.integral_symm a (2 * a - t)] at h2
      simp only [v', g', F', h3, h1, h2]
      abel)
    (fun t ht => hF_le (2 * a - t) (hmap t ht))
    (fun t ht => by
      have h1 : 2 * a - a = a := by ring
      simp only [v', g', h1, norm_neg]
      have : -g (2 * a - t) - -g a = -(g (2 * a - t) - g a) := by abel
      rw [this, norm_neg]
      exact hE₀_bound (2 * a - t) (hmap t ht))
  have hxa : ‖x' a‖ = ‖x a‖ := by simp [x', show 2 * a - a = a by ring]
  rw [hB_eq, hF_eq_int, hxa] at hfwd
  intro hMa
  have hMa' : ∫ τ in a..b, |τ - a| * b' τ ≤ C := by
    have h := intervalIntegral.integral_comp_sub_left (fun t => |t - a| * b_wt t) (2 * a) (a := a) (b := b)
    have h1 : 2 * a - b = t₀ := by unfold b; ring
    have h2 : 2 * a - a = a := by ring
    rw [h1, h2] at h
    have heq : ∫ τ in a..b, |τ - a| * b' τ = ∫ τ in a..b, |2 * a - τ - a| * b_wt (2 * a - τ) := by
      refine intervalIntegral.integral_congr fun τ _ => ?_
      have : |2 * a - τ - a| = |τ - a| := by
        rw [show 2 * a - τ - a = -(τ - a) by ring, abs_neg]
      simp [b', this]
    rw [heq, h]; exact hMa
  obtain ⟨hv1, hF1⟩ := hfwd hMa'
  refine ⟨fun t ht => ?_, hF1⟩
  have hτ : 2 * a - t ∈ Icc a b := ⟨by linarith [ht.2], by unfold b; linarith [ht.1]⟩
  have h := hv1 (2 * a - t) hτ
  simpa [v', show 2 * a - (2 * a - t) = t by ring] using h

end
end CoulombR12.FirstMoment
