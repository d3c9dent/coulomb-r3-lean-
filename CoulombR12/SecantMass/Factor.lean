import CoulombR12.Mixed.Quadratic

/-! Restricted secant masses and the normalized inverse cube factors. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SecantMass
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Repeat Passages.Mixed
variable {N K s u : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}

/-- Pointwise Hölder factorization, with the normalization N inside
both inverse-cube densities. -/
theorem factor (hn : 0 < N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ((N*x^3)⁻¹)^(2/3:ℝ) * ((N*y^3)⁻¹)^(1/3:ℝ) = (N*x^2*y)⁻¹ := by
  have e : (((N*x^3)⁻¹)^(2/3:ℝ) * ((N*y^3)⁻¹)^(1/3:ℝ))^3 = ((N*x^2*y)⁻¹)^3 := by
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
      ← Real.rpow_mul_natCast (by positivity),
      show (2/3:ℝ)*(↑(3:ℕ):ℝ) = ↑(2:ℕ) by norm_num,
      show (1/3:ℝ)*(↑(3:ℕ):ℝ) = 1 by norm_num,
      Real.rpow_natCast,Real.rpow_one]
    field_simp
  exact le_antisymm (le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity) e.le)
    (le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity) e.ge)

theorem piece_int (hn : 0 < N) (R : Regular s r) (G : Regular u q)
    (l : J ⊆ Icc 0 s) (m : J ⊆ Icc 0 u) :
    IntegrableOn (fun t => (N*r t^2*q t)⁻¹) J := by
  have a : Icc (0:ℝ) (min s u) ⊆ Icc 0 s := Icc_subset_Icc_right (min_le_left s u)
  have b : Icc (0:ℝ) (min s u) ⊆ Icc 0 u := Icc_subset_Icc_right (min_le_right s u)
  have hc : ContinuousOn (fun t => (N*r t^2*q t)⁻¹) (Icc 0 (min s u)) :=
    ((continuousOn_const.mul ((R.cont.mono a).pow 2)).mul (G.cont.mono b)).inv₀
      fun t ht => (mul_pos (mul_pos hn (pow_pos (R.pos t (a ht)) 2)) (G.pos t (b ht))).ne'
  exact (hc.integrableOn_compact isCompact_Icc).mono_set
    fun t ht => ⟨(l ht).1,le_min (l ht).2 (m ht).2⟩

end
end CoulombR12.SecantMass
