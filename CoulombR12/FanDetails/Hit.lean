import CoulombR12.Fan.Present

/-! The closed four-b hit radius at the prescribed clipped witness and its time error, before passing to the open five-b test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.FanDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Fan
set_option synthInstance.maxSize 8192

attribute [local irreducible] Fan.inner Fan.scale

theorem hit
    {N : ℕ} {s σ M K : ℝ} {P : GroupSystem N} {i j : Fin N}
    (hN : 1 ≤ N) (hσ0 : 0 ≤ σ) (hσs : σ ≤ s) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hshort : M * (s - σ) ≤ Fan.inner N)
    (hinner : Fan.inner N ≤ Fan.scale N / 4)
    (hbudget : 2 * (K + 1) * Fan.inner N ≤ Fan.scale N / 4)
    (hPN : P.N = N)
    (hLip : ∀ (l : Fin N) (u v : ℝ), u ∈ Icc 0 s → v ∈ Icc 0 s →
      ‖P.x l u - P.x l v‖ ≤ M * |u - v| ∧ ‖P.v l u - P.v l v‖ ≤ M * |u - v|)
    (z z' : ℝ → PhasePoint)
    (hrepl : ∀ u ∈ Icc 0 σ,
      (‖(z u).1 - P.x i u‖ ≤ K * Fan.inner N ∧ ‖(z u).2 - P.v i u‖ ≤ K * Fan.inner N) ∧
      (‖(z' u).1 - P.x j u‖ ≤ K * Fan.inner N ∧ ‖(z' u).2 - P.v j u‖ ≤ K * Fan.inner N))
    {t : ℝ} (ht : t ∈ Icc 0 s) (hwitness : P.r i j t * P.qScale i j t ≤ Fan.inner N) :
    ∃ u : ℝ, u = min t σ ∧ u ∈ Icc 0 σ ∧ t-u ∈ Icc 0 (s-σ) ∧
    ‖(z u).1 - (z' u).1‖ ≤ 4 * Fan.scale N / min 1 (max (Real.sqrt (Fan.scale N)) ‖(z u).2 - (z' u).2‖) := by
  let u := min t σ
  have hu : u ∈ Icc 0 σ := ⟨le_min ht.1 hσ0, min_le_right _ _⟩
  have hu' : u ∈ Icc 0 s := ⟨hu.1, hu.2.trans hσs⟩
  have hgap : |u - t| ≤ s - σ := by
    change |min t σ - t| ≤ s - σ
    by_cases h : t ≤ σ
    · rw [min_eq_left h, sub_self, abs_zero]
      exact sub_nonneg.mpr hσs
    · rw [min_eq_right (le_of_not_ge h), abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)), neg_sub]
      exact sub_le_sub ht.2 le_rfl
  have hcost : M * |u - t| ≤ Fan.inner N := (mul_le_mul_of_nonneg_left hgap hM).trans hshort
  have bound (x y v : R3) (hxy : ‖x - y‖ ≤ K * Fan.inner N)
      (hyv : ‖y - v‖ ≤ Fan.inner N) : ‖x - v‖ ≤ (K + 1) * Fan.inner N := by
    calc
      _ ≤ ‖x - y‖ + ‖y - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by rw [add_mul,one_mul]; exact add_le_add hxy hyv
  obtain ⟨⟨hx, hv⟩, ⟨hx', hv'⟩⟩ := hrepl u hu
  have hw : ‖P.x i t - P.x j t‖ *
      min 1 (‖P.x i t - P.x j t‖ + ‖P.v i t - P.v j t‖ +
        (Real.sqrt ((N : ℝ) * ‖P.x i t - P.x j t‖))⁻¹) ≤ Fan.inner N := by
    simpa only [GroupSystem.r, GroupSystem.qScale, GroupSystem.vRel, hPN] using hwitness
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hle := fan_physical_hit_transfer hN' (add_nonneg hK zero_le_one) hinner hbudget
    (bound _ _ _ hx ((hLip i u t hu' ht).1.trans hcost))
    (bound _ _ _ hx' ((hLip j u t hu' ht).1.trans hcost))
    (bound _ _ _ hv ((hLip i u t hu' ht).2.trans hcost))
    (bound _ _ _ hv' ((hLip j u t hu' ht).2.trans hcost)) hw
  have gap : t-u ∈ Icc 0 (s-σ) := ⟨sub_nonneg.mpr (min_le_left t σ), by
    rw [←neg_sub u t];exact (neg_le_abs _).trans hgap⟩
  exact ⟨u,rfl,hu,gap,hle⟩

end
end CoulombR12.FanDetails
