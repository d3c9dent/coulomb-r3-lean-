import CoulombR3.Section2.Terminal

/-! The two-coordinate penalty and the dot product gain before summing over the two pieces. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.StampDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type*} {s : Finset V} {a b c : V} {t : V → ℝ}

variable [Fintype V] {G : SimpleGraph V} {m : ℕ} {B c₀ L D : ℝ}

lemma size (c₀ B L : ℝ) (H : StampedSubgraph G (Fin m)) :
    graphSizeD c₀ B L H = max ((edgeCount H:ℝ)/(c₀*L)) (stampVariation H/B) := rfl

lemma norm (hc : 0 < c₀) (hb : 0 < B) (hl : 0 < L)
    (H : StampedSubgraph G (Fin m)) :
    penaltyS c₀ B L H =
      L * (((edgeCount H:ℝ)/(c₀*L))^2 + (stampVariation H/B)^2) := by
  unfold penaltyS
  field_simp

lemma minor (hc : 0 < c₀) (hb : 0 < B) (hl : 0 < L)
    (H : StampedSubgraph G (Fin m)) {x y : ℝ}
    (hx : (edgeCount H:ℝ)/(c₀*L) ≤ x) (hy : stampVariation H/B ≤ y) :
    penaltyS c₀ B L H ≤ L*(x^2+y^2) := by
  rw [norm hc hb hl]
  have n := stampVariation_nonneg H
  exact mul_le_mul_of_nonneg_left (add_le_add
    (pow_le_pow_left₀ (by positivity) hx _) (pow_le_pow_left₀ (by positivity) hy _)) hl.le

theorem dot (hc : 0 < c₀) (hb : 0 < B) (hl : 0 < L) (hd : 0 ≤ D)
    (H P Q : StampedSubgraph G (Fin m)) (x₁ x₂ y₁ y₂ : ℝ)
    (sx : (edgeCount H:ℝ)/(c₀*L) = x₁+x₂) (sy : stampVariation H/B = y₁+y₂)
    (p₁ : (edgeCount P:ℝ)/(c₀*L) ≤ x₁) (q₁ : stampVariation P/B ≤ y₁)
    (p₂ : (edgeCount Q:ℝ)/(c₀*L) ≤ x₂) (q₂ : stampVariation Q/B ≤ y₂)
    (part : D/4 ≤ x₁ ∧ D/4 ≤ x₂ ∨ D/4 ≤ y₁ ∧ D/4 ≤ y₂) :
    L*D^2/8 ≤ 2*L*(x₁*x₂ + y₁*y₂) ∧
    2*L*(x₁*x₂ + y₁*y₂) ≤ penaltyS c₀ B L H - penaltyS c₀ B L P - penaltyS c₀ B L Q := by
  have nP := stampVariation_nonneg P
  have nQ := stampVariation_nonneg Q
  have a : 0 ≤ x₁ := le_trans (by positivity) p₁
  have b : 0 ≤ x₂ := le_trans (by positivity) p₂
  have d : 0 ≤ y₁ := le_trans (by positivity) q₁
  have e : 0 ≤ y₂ := le_trans (by positivity) q₂
  constructor
  · have h : (D/4)*(D/4) ≤ x₁*x₂ + y₁*y₂ := by
      rcases part with ⟨u,v⟩|⟨u,v⟩
      · exact (mul_le_mul u v (by positivity) a).trans (le_add_of_nonneg_right (mul_nonneg d e))
      · exact (mul_le_mul u v (by positivity) d).trans (le_add_of_nonneg_left (mul_nonneg a b))
    linarith only [mul_le_mul_of_nonneg_left h hl.le]
  · rw [norm hc hb hl H,sx,sy]
    linarith only [minor hc hb hl P p₁ q₁,minor hc hb hl Q p₂ q₂]

end
end CoulombR12.StampDetails
