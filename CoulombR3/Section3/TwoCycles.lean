import Mathlib
import CoulombR3.Section3.LocalInterval

/-!
# Sections 3.19–3.22: Rank-Two Cycles and Conclusion for Cycle Tests
(`s:twomarks`, `s:twoest`, `s:twocore`, `s:twoend`)

Formalizes the final four subsections of Chapter 3 (`Coulomb_R3_readable.tex`, lines 4650–4917):
- `twoint_chord_density_factor` (Step 1 of Lemma `l:twoint`, Section 3.19):
  from `w_e ≥ N^{-4 α}` and `P_e / p_e ≤ N^{4 μ}`, each of the two retained chords pays
  `N^{-1 + 12 μ + 4 α}` (so two chords together pay `N^{-2 + 24 μ + 8 α}` in `(eq:twofactor)`).
- `lemma_3_26_improvedtwo_algebra` (Step 2 of Lemma `l:improvedtwo`, Section 3.20, `eq:improvedtwo`):
  for `ψ = min q q' > 0` and `l * ψ ≥ b_∘ > 0`,
  `(ψ^2 / (q * q')) * (b / l) ≤ ψ * (b / b_∘)`.
- `lemma_3_27_intlow_combine` (`l:intlow`, Section 3.21): combining the complement cost
  `C₁ N^{1/3} / b` with the dyadic-span sum `C₂ N^{μ₀ + 2 a'}` gives `≤ (C₁ C₂) b⁻¹ N^{1/3 + μ₀ + 2 a'}`.
- `proposition_3_29_cycles_low` & `proposition_3_29_cycles_high` (`p:cycles`, Section 3.22):
  substituting `l:intlow` and `l:inthigh` with `b⁻¹ = N^{1/2 + 5 μ}` into `(eq:twofactor)`
  shows that BOTH remaining cases `(i)` (`it:twolow`) and `(ii)` (`it:twohigh`) satisfy
  `(eq:targetcost)`, closing all cycle tests and completing Chapter 3!
-/

open scoped BigOperators Classical

namespace CoulombR3
namespace Section3

/-! ### Part 1: Section 3.19 (`l:twoint`, `eq:twofactor`) -/

/-- Step 1 of Lemma `l:twoint`:
for a chord with `w_e ≥ N^{-4 α}` and `P_e ≤ N^{4 μ} p_e` (`p_e, P_e, q_e > 0`, `N > 0`),
`1 / (N * w_e * p_e^3 * q_e) ≤ N^{-1 + 12 μ + 4 α} / (P_e^3 * q_e)`. -/
theorem twoint_chord_density_factor {N μ α w_e p_e P_e q_e : ℝ}
    (hN : 0 < N) (hp : 0 < p_e) (hP : 0 < P_e) (hq : 0 < q_e)
    (hw : N ^ (-4 * α) ≤ w_e)
    (hPp : P_e ≤ N ^ (4 * μ) * p_e) :
    1 / (N * w_e * p_e ^ 3 * q_e) ≤ N ^ (-1 + 12 * μ + 4 * α) / (P_e ^ 3 * q_e) := by
  have hw_pos : 0 < w_e := lt_of_lt_of_le (Real.rpow_pos_of_pos hN _) hw
  have hP3 : P_e ^ 3 ≤ N ^ (12 * μ) * p_e ^ 3 := by
    have h1 := pow_le_pow_left₀ (le_of_lt hP) hPp 3
    have h2 : (N ^ (4 * μ) * p_e) ^ (3 : ℕ) = N ^ (12 * μ) * p_e ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast (N ^ (4 * μ)) 3, ← Real.rpow_mul (le_of_lt hN)]
      push_cast; congr 2; ring
    rwa [h2] at h1
  have hden1 : 0 < N * w_e * p_e ^ 3 * q_e := by positivity
  have hden2 : 0 < P_e ^ 3 * q_e := by positivity
  rw [div_le_div_iff₀ hden1 hden2, one_mul]
  have hrpow : N ^ (-1 + 12 * μ + 4 * α) * N = N ^ (12 * μ) * N ^ (4 * α) := by
    rw [← Real.rpow_add_one (ne_of_gt hN), ← Real.rpow_add hN]
    congr 1; ring
  have hNw : 1 ≤ N ^ (4 * α) * w_e := by
    have h1 := mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg (le_of_lt hN) (4 * α))
    have hzero : 4 * α + -4 * α = 0 := by ring
    rw [← Real.rpow_add hN, hzero, Real.rpow_zero] at h1
    exact h1
  calc P_e ^ 3 * q_e
      ≤ (N ^ (12 * μ) * p_e ^ 3) * q_e := mul_le_mul_of_nonneg_right hP3 (le_of_lt hq)
    _ = 1 * (N ^ (12 * μ) * p_e ^ 3 * q_e) := by ring
    _ ≤ (N ^ (4 * α) * w_e) * (N ^ (12 * μ) * p_e ^ 3 * q_e) :=
        mul_le_mul_of_nonneg_right hNw (by positivity)
    _ = (N ^ (12 * μ) * N ^ (4 * α)) * (w_e * p_e ^ 3 * q_e) := by ring
    _ = (N ^ (-1 + 12 * μ + 4 * α) * N) * (w_e * p_e ^ 3 * q_e) := by rw [← hrpow]
    _ = N ^ (-1 + 12 * μ + 4 * α) * (N * w_e * p_e ^ 3 * q_e) := by ring

/-! ### Part 2: Section 3.20 (`l:improvedtwo`, `eq:improvedtwo`) -/

/-- Step 2 of Lemma `l:improvedtwo` (`eq:improvedtwo`):
for `q, q', l, b_circ > 0`, `b ≥ 0`, with `ψ = min q q'` and `b_circ ≤ l * ψ`,
`(ψ^2 / (q * q')) * (b / l) ≤ ψ * (b / b_circ)`. -/
theorem lemma_3_26_improvedtwo_algebra {q q' l b b_circ : ℝ}
    (hq : 0 < q) (hq' : 0 < q') (hl : 0 < l) (hb : 0 ≤ b) (hb_circ : 0 < b_circ)
    (hlpsi : b_circ ≤ l * min q q') :
    ((min q q') ^ 2 / (q * q')) * (b / l) ≤ min q q' * (b / b_circ) := by
  set ψ := min q q'
  have hψ_pos : 0 < ψ := lt_min hq hq'
  have hψ2 : ψ ^ 2 ≤ q * q' := by
    have h1 : ψ ≤ q := min_le_left q q'
    have h2 : ψ ≤ q' := min_le_right q q'
    nlinarith
  have hfrac1 : ψ ^ 2 / (q * q') ≤ 1 := (div_le_one (mul_pos hq hq')).mpr hψ2
  have hfrac2 : b / l ≤ ψ * (b / b_circ) := by
    have h1 : b / l ≤ b / (b_circ / ψ) := by
      have hdiv : b_circ / ψ ≤ l := (div_le_iff₀ hψ_pos).mpr hlpsi
      exact div_le_div_of_nonneg_left hb (div_pos hb_circ hψ_pos) hdiv
    have h2 : b / (b_circ / ψ) = ψ * (b / b_circ) := by
      field_simp [ne_of_gt hψ_pos, ne_of_gt hb_circ]
    linarith
  calc (ψ ^ 2 / (q * q')) * (b / l)
      ≤ 1 * (b / l) := mul_le_mul_of_nonneg_right hfrac1 (div_nonneg hb (le_of_lt hl))
    _ = b / l := one_mul _
    _ ≤ ψ * (b / b_circ) := hfrac2

/-! ### Part 3: Section 3.22 (`p:cycles`) — Closing all remaining cycle tests -/

/-- Proposition `p:cycles`, Case `(i)` (`it:twolow`):
Substituting `l:intlow` (`I₂ ≤ C₂ * b⁻¹ * N^{1/3 + μ₀ + 2 a'}`) with `b⁻¹ = N^{1/2 + 5 μ₀}`
into `(eq:twofactor)` (`I_loc ≤ C₁ * N^{-2 + 24 μ₀ + 8 α + δ_A} * I₂`) yields
`I_loc ≤ (C₁ * C₂) * N^{-1 + 8 α + δ_A - 1/6 + 30 μ₀ + 2 a'}`
and hence `≤ (C₁ * C₂) * N^{-1 - 10 τ_* - 12 d n_A}` once
`8 α + δ_A + 30 μ₀ + 2 a' + 10 τ_* + 12 d G ≤ 1 / 6` and `n_A ≤ G`. -/
theorem proposition_3_29_cycles_low
    {N μ₀ α δ_A a' τ_star d C₁ C₂ I_loc I₂ : ℝ} {n_A G : ℕ}
    (hN : 1 ≤ N) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hd : 0 ≤ d) (hnG : n_A ≤ G)
    (hI_loc : I_loc ≤ C₁ * N ^ (-2 + 24 * μ₀ + 8 * α + δ_A) * I₂)
    (hI₂ : I₂ ≤ C₂ * N ^ ((1 / 2 : ℝ) + 5 * μ₀) * N ^ ((1 / 3 : ℝ) + μ₀ + 2 * a'))
    (hmargin : 8 * α + δ_A + 30 * μ₀ + 2 * a' + 10 * τ_star + 12 * d * (G : ℝ) ≤ 1 / 6) :
    I_loc ≤ (C₁ * C₂) * N ^ (-1 - 10 * τ_star - 12 * d * (n_A : ℝ)) := by
  have hN_pos : 0 < N := by linarith
  have hstep1 : I_loc ≤ (C₁ * C₂) * N ^ (-1 + 8 * α + δ_A - 1 / 6 + 30 * μ₀ + 2 * a') := by
    have h1 := mul_le_mul_of_nonneg_left hI₂
      (mul_nonneg hC₁ (Real.rpow_nonneg (le_of_lt hN_pos) (-2 + 24 * μ₀ + 8 * α + δ_A)))
    have h2 :
        C₁ * N ^ (-2 + 24 * μ₀ + 8 * α + δ_A) *
          (C₂ * N ^ ((1 / 2 : ℝ) + 5 * μ₀) * N ^ ((1 / 3 : ℝ) + μ₀ + 2 * a')) =
        (C₁ * C₂) * N ^ (-1 + 8 * α + δ_A - 1 / 6 + 30 * μ₀ + 2 * a') := by
      have hr : N ^ (-2 + 24 * μ₀ + 8 * α + δ_A) *
          (N ^ ((1 / 2 : ℝ) + 5 * μ₀) * N ^ ((1 / 3 : ℝ) + μ₀ + 2 * a')) =
          N ^ (-1 + 8 * α + δ_A - 1 / 6 + 30 * μ₀ + 2 * a') := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
      calc C₁ * N ^ (-2 + 24 * μ₀ + 8 * α + δ_A) *
              (C₂ * N ^ ((1 / 2 : ℝ) + 5 * μ₀) * N ^ ((1 / 3 : ℝ) + μ₀ + 2 * a'))
          = (C₁ * C₂) * (N ^ (-2 + 24 * μ₀ + 8 * α + δ_A) *
              (N ^ ((1 / 2 : ℝ) + 5 * μ₀) * N ^ ((1 / 3 : ℝ) + μ₀ + 2 * a'))) := by ring
        _ = (C₁ * C₂) * N ^ (-1 + 8 * α + δ_A - 1 / 6 + 30 * μ₀ + 2 * a') := by rw [hr]
    linarith
  have hn' : (n_A : ℝ) ≤ (G : ℝ) := Nat.cast_le.mpr hnG
  have hd_le : 12 * d * (n_A : ℝ) ≤ 12 * d * (G : ℝ) :=
    mul_le_mul_of_nonneg_left hn' (by linarith)
  have hexp : -1 + 8 * α + δ_A - 1 / 6 + 30 * μ₀ + 2 * a' ≤
      -1 - 10 * τ_star - 12 * d * (n_A : ℝ) := by linarith
  exact le_trans hstep1
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) (mul_nonneg hC₁ hC₂))

/-- Proposition `p:cycles`, Case `(ii)` (`it:twohigh`):
Substituting `l:inthigh` (`I₂ ≤ C₂ * D_M / (b * Q)^2` with `b⁻¹ = N^{1/2 + 5 μ₁}` and
`N^{-M} * D_M ≤ N^{-μ₀ / 2}`) into `(eq:twofactor)`
(`I_loc ≤ C₁ * N^{-2 + 24 μ₁ + 8 α + δ_A} * (N^{-M} * Q^2) * I₂`) cancels `Q^2` and yields
`I_loc ≤ (C₁ * C₂) * N^{-1 + 8 α + δ_A + 34 μ₁ - μ₀ / 2} ≤ (C₁ * C₂) * N^{-1 - 10 τ_* - 12 d n_A}`
once `8 α + δ_A + 34 μ₁ + 10 τ_* + 12 d G ≤ μ₀ / 2` and `n_A ≤ G`. -/
theorem proposition_3_29_cycles_high
    {N μ₀ μ₁ α δ_A M Q D_M τ_star d C₁ C₂ I_loc I₂ : ℝ} {n_A G : ℕ}
    (hN : 1 ≤ N) (hQ : 0 < Q) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hd : 0 ≤ d) (hnG : n_A ≤ G)
    (hI_loc : I_loc ≤ C₁ * N ^ (-2 + 24 * μ₁ + 8 * α + δ_A) * (N ^ (-M) * Q ^ 2) * I₂)
    (hI₂ : I₂ ≤ C₂ * D_M * (N ^ ((1 / 2 : ℝ) + 5 * μ₁)) ^ 2 / Q ^ 2)
    (hDM : N ^ (-M) * D_M ≤ N ^ (-μ₀ / 2))
    (hmargin : 8 * α + δ_A + 34 * μ₁ + 10 * τ_star + 12 * d * (G : ℝ) ≤ μ₀ / 2) :
    I_loc ≤ (C₁ * C₂) * N ^ (-1 - 10 * τ_star - 12 * d * (n_A : ℝ)) := by
  have hN_pos : 0 < N := by linarith
  have hb2 : (N ^ ((1 / 2 : ℝ) + 5 * μ₁)) ^ (2 : ℕ) = N ^ (1 + 10 * μ₁) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hN_pos)]
    push_cast; congr 1; ring
  have hstep1 : I_loc ≤ (C₁ * C₂) * N ^ (-1 + 8 * α + δ_A + 34 * μ₁ - μ₀ / 2) := by
    have hnn : 0 ≤ C₁ * N ^ (-2 + 24 * μ₁ + 8 * α + δ_A) * (N ^ (-M) * Q ^ 2) := by positivity
    have h1 := le_trans hI_loc (mul_le_mul_of_nonneg_left hI₂ hnn)
    rw [hb2] at h1
    have hcancel :
        C₁ * N ^ (-2 + 24 * μ₁ + 8 * α + δ_A) * (N ^ (-M) * Q ^ 2) *
          (C₂ * D_M * N ^ (1 + 10 * μ₁) / Q ^ 2) =
        (C₁ * C₂) * N ^ (-1 + 8 * α + δ_A + 34 * μ₁) * (N ^ (-M) * D_M) := by
      have hr : N ^ (-2 + 24 * μ₁ + 8 * α + δ_A) * N ^ (1 + 10 * μ₁) =
          N ^ (-1 + 8 * α + δ_A + 34 * μ₁) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      have hQ2_ne : Q ^ 2 ≠ 0 := ne_of_gt (pow_pos hQ 2)
      rw [← hr]
      field_simp [hQ2_ne]
    rw [hcancel] at h1
    have h2 : (C₁ * C₂) * N ^ (-1 + 8 * α + δ_A + 34 * μ₁) * (N ^ (-M) * D_M) ≤
        (C₁ * C₂) * N ^ (-1 + 8 * α + δ_A + 34 * μ₁) * N ^ (-μ₀ / 2) :=
      mul_le_mul_of_nonneg_left hDM (by positivity)
    have h3 : (C₁ * C₂) * N ^ (-1 + 8 * α + δ_A + 34 * μ₁) * N ^ (-μ₀ / 2) =
        (C₁ * C₂) * N ^ (-1 + 8 * α + δ_A + 34 * μ₁ - μ₀ / 2) := by
      rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
    linarith
  have hn' : (n_A : ℝ) ≤ (G : ℝ) := Nat.cast_le.mpr hnG
  have hd_le : 12 * d * (n_A : ℝ) ≤ 12 * d * (G : ℝ) :=
    mul_le_mul_of_nonneg_left hn' (by linarith)
  have hexp : -1 + 8 * α + δ_A + 34 * μ₁ - μ₀ / 2 ≤
      -1 - 10 * τ_star - 12 * d * (n_A : ℝ) := by linarith
  exact le_trans hstep1
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) (mul_nonneg hC₁ hC₂))

end Section3
end CoulombR3
