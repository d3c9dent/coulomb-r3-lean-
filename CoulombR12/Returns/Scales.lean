import CoulombR12.Returns.Pair

/-! On the radius range p ≥ N^(-B), each fixed use of (avg:pair) may lose
an arbitrarily small power, uniformly in the choice of compact sets. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Returns
variable {T R s t u a d p q r A c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

variable {B : ℝ} {n : ℕ}

lemma rpow_three (x : ℝ) : x ^ (3:ℝ) = x ^ (3:ℕ) := by simp

lemma absorb_constant (C : ℝ) (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^(η/2) ≤ (n:ℝ)^η := by
  filter_upwards [Subpower.const C _ (half_pos he),eventually_gt_atTop 0] with n hn hp
  have g : 0 < (n:ℝ) := by exact_mod_cast hp
  exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (n:ℝ)^(η/2))).trans_eq
    (by rw [← Real.rpow_add g,add_halves])

lemma scale_relax (hp : 0 < p) (hB : 0 < B) (he : 0 < η) (hn : 0 < (n:ℝ))
    (low : (n:ℝ)^(-B) ≤ p) :
    p ^ (3 - (η/2)/B) ≤ (n:ℝ)^(η/2) * p^3 := by
  have v := div_pos (half_pos he) hB
  have m := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn _) low (neg_nonpos.mpr v.le)
  rw [← Real.rpow_mul hn.le,neg_mul_neg,mul_div_cancel₀ _ hB.ne'] at m
  rw [sub_eq_add_neg,Real.rpow_add hp,rpow_three,mul_comm]
  exact mul_le_mul_of_nonneg_right m (by positivity)

lemma total_bound {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (he : 0 < η) : ∀ᶠ n : ℕ in atTop, ∀ (S : Set X) (r : ℝ), 1 ≤ r →
      ν.real S ≤ (n:ℝ)^η * r^3 := by
  filter_upwards [Subpower.const (ν.real univ) η he] with n hn S r hr
  exact ((measureReal_mono (subset_univ S)).trans hn).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr))

theorem scale_integral (h : returnCondition W P) (S : Threshold W μ)
    (hR : 0 < R) (hd : 0 < d) (he : 0 < η) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Set PhasePoint), (∀ z ∈ K, S.s n/2 ≤ W.Γ z) →
      ∀ r : ℝ, (n:ℝ)^(-B) ≤ r →
      (tests T R d).real (restricted P K r) ≤ (n:ℝ)^η * r^3 := by
  obtain ⟨k,C,kl,cp,g⟩ := avg_pair h S hR hd (div_pos (half_pos he) hB)
  have l := (Subpower.const C).mul (S.cost (by norm_num : (0:ℝ) ≤ 2)
    (show 0 ≤ 2*k by linarith)) (fun n => by have := S.pos n; positivity)
  filter_upwards [l _ (half_pos he),total_bound (tests T R d) he,eventually_gt_atTop 0]
    with n a b np K w r low
  have hn : 0 < (n:ℝ) := by exact_mod_cast np
  have hr := (Real.rpow_pos_of_pos hn _).trans_le low
  rcases lt_or_ge r 1 with u|u
  · refine (g n K w _ hr u).trans ?_
    refine (mul_le_mul a (scale_relax hr hB he hn low) (by positivity) (by positivity)).trans_eq ?_
    rw [← mul_assoc,← Real.rpow_add hn,add_halves]
  exact b _ _ u

/-- No lower bound on the radii is needed in the large-perturbation branch. -/
lemma large_shift {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (S : Threshold W μ) (he : 0 < η) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ (U : Set X) (p : ℝ), c*S.s n ≤ p →
      ν.real U ≤ (n:ℝ)^η * p^3 := by
  have a := (Subpower.const (ν.real univ)).mul
    (S.cost (inv_nonneg.mpr hc.le) (by norm_num : (0:ℝ) ≤ 3))
    (fun n => by have := S.pos n; positivity)
  filter_upwards [a _ he] with n hn U p hp
  have s := S.pos n
  refine (measureReal_mono (subset_univ U)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos hc s).le hp 3) (by positivity : 0 ≤ (n:ℝ)^η))
  rw [rpow_three] at hn
  exact (le_of_eq (by field_simp : ν.real univ =
    ν.real univ * (c⁻¹/S.s n)^3 * (c*S.s n)^3)).trans
    (mul_le_mul_of_nonneg_right hn (by positivity))

end Returns
end
end CoulombR12
