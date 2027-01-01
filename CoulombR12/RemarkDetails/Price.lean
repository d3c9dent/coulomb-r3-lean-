import CoulombR12.Returns.Pair

/-! One use of the restricted return estimate at a polynomial scale. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RemarkDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace
variable {T R d γ : ℝ}

open Returns
variable {P : Density T} {μ : Measure PhasePoint} {w : Weights}
    {A m δ : ℝ} {B : ℕ}

/-- At boundedly many lags the accuracy is chosen before the exponent
in (W). The two equal losses here are from the fixed constants with inverse
weights, and from the lower bound on the radius. -/
theorem one_use (h : returnCondition w P) (S : Threshold w μ)
    (hr : 0 < R) (hd : 0 < d) (ha : 0 < A) (hp : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Set PhasePoint), (∀ z ∈ K, S.s n / 2 ≤ w.Γ z) →
      ∀ r : ℝ, (n:ℝ)^(-A) ≤ r →
        (tests T R d).real (restricted P K r) ≤ (n:ℝ)^δ * r^3 := by
  let η := (δ/2)/A
  have ep : 0 < η := div_pos (half_pos hp) ha
  obtain ⟨k,C,hk,_,b⟩ := avg_pair h S hr hd ep
  have l := (Subpower.const C).mul (S.cost (by norm_num : (0:ℝ) ≤ 2)
    (show 0 ≤ 2*k by linarith)) (fun n => by have := S.pos n; positivity)
  have all := Subpower.const ((tests T R d).real univ)
  filter_upwards [l _ (half_pos hp),all _ hp,eventually_gt_atTop 0] with n f g hn K hK r lo
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have rp := lt_of_lt_of_le (Real.rpow_pos_of_pos np (-A)) lo
  rcases lt_or_ge r 1 with u|u
  · have cheap : r ^ (-η) ≤ (n:ℝ)^(δ/2) := by
      apply (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos np (-A)) lo (neg_nonpos.mpr ep.le)).trans
      rw [← Real.rpow_mul np.le,neg_mul_neg,show A*η = δ/2 by unfold η; field_simp]
    apply (b n K hK r rp u).trans
    rw [sub_eq_neg_add,Real.rpow_add rp,show r^(3:ℝ) = r^3 by norm_cast,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (mul_le_mul f cheap (by positivity) (by positivity)).trans
    rw [← Real.rpow_add np,add_halves]
  exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans
    (g.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ u)))

end
end CoulombR12.RemarkDetails
