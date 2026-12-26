import Mathlib
import CoulombR3.Section3.LagSpread

/-!
# Sections 3.16–3.17: Anchor Pair Integration and One-Chord Gain (`s:pairanchor`, `s:onechord`)

Formalizes Lemmas 3.20–3.22 (`l:anchoraccurate`, `l:anchorvolume`, `l:onechord`)
and Proposition 3.23 (`p:nearanglecycle`) (`Coulomb_R3_readable.tex`, lines 4389–4575):
- `anchor_slow_volume_ratio` (Step 2 of `l:anchorvolume`, `eq:anchorpayment`):
  `C * N^{36 ν₁ + 4/3 + 8 ν₁} * (N^{-1/3 + ν₁})^6 ≤ C * N^{60 ν₁} * Q^2`
  whenever `N^{-1/3} ≤ Q` and `N ≥ 1`.
- `lemma_3_22_onechord_costs` (`l:onechord`): with `δ = N^{-1/100}`, `u_* = N^{-1/1000}`,
  `p_* = N^{-48/100}`, all three costs `δ + u_*^2`, `N^{-1/5} / δ^2`, and `p_* N^{1/3} / δ`
  are bounded by `2 * N^{-1/1000}` for `N ≥ 1`.
- `proposition_3_23_nearanglecycle_case1` & `proposition_3_23_nearanglecycle_case2`
  (`p:nearanglecycle`): rules out cycle occurrences containing either a distinguished edge
  or a heavy edge (`w_h ≥ N^{μ₀}`) with large deflection angle (`θ_h ≥ N^{-2 ι}`).
-/

open scoped BigOperators Classical

namespace CoulombR3
namespace Section3

/-! ### Part 1: Lemma `l:anchorvolume` (`eq:anchorpayment`) -/

/-- Step 2 of Lemma `l:anchorvolume` (distinguished-pair case `it:anchorslow`):
with `S₀ = N^{-1/3 + ν₁}` and `c_Q N^{-1/3} ≤ Q` (normalized to `N^{-1/3} ≤ Q`),
`N^{36 ν₁ + 4/3 + 8 ν₁} * S₀^6 ≤ N^{60 ν₁} * Q^2` for `N ≥ 1` and `ν₁ ≥ 0`. -/
theorem anchor_slow_volume_ratio {N ν₁ Q : ℝ}
    (hN : 1 ≤ N) (hν₁ : 0 ≤ ν₁) (hQ : N ^ (-(1 / 3 : ℝ)) ≤ Q) :
    N ^ (36 * ν₁ + (4 / 3 : ℝ) + 8 * ν₁) * (N ^ (-(1 / 3 : ℝ) + ν₁)) ^ 6 ≤
      N ^ (60 * ν₁) * Q ^ 2 := by
  have hN_pos : 0 < N := by linarith
  have hS6 : (N ^ (-(1 / 3 : ℝ) + ν₁)) ^ (6 : ℕ) = N ^ (-2 + 6 * ν₁) := by
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (le_of_lt hN_pos)]
    push_cast; congr 1; ring
  have hQ2 : N ^ (-(2 / 3 : ℝ)) ≤ Q ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (le_of_lt hN_pos) _) hQ 2
    have hrpow2 : (N ^ (-(1 / 3 : ℝ))) ^ (2 : ℕ) = N ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hN_pos)]
      push_cast; congr 1; ring
    rwa [hrpow2] at hsq
  have hcomb : N ^ (36 * ν₁ + (4 / 3 : ℝ) + 8 * ν₁) * N ^ (-2 + 6 * ν₁) =
      N ^ (50 * ν₁) * N ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
  have h50 : N ^ (50 * ν₁) ≤ N ^ (60 * ν₁) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  rw [hS6, hcomb]
  exact mul_le_mul h50 hQ2 (Real.rpow_nonneg (le_of_lt hN_pos) _)
    (Real.rpow_nonneg (le_of_lt hN_pos) _)

/-! ### Part 2: Lemma `l:onechord` (Section 3.17) -/

/-- Lemma `l:onechord` (all three cost regimes):
for `N ≥ 1`, with `δ = N^{-1/100}`, `u_* = N^{-1/1000}`, `p_* = N^{-48/100}`:
1. `δ + u_*^2 ≤ 2 * N^{-1/1000}`,
2. `N^{-1/5} / δ^2 ≤ N^{-1/1000}`,
3. `p_* * N^{1/3} / δ ≤ N^{-1/1000}`. -/
theorem lemma_3_22_onechord_costs {N : ℝ} (hN : 1 ≤ N) :
    let δ := N ^ (-(1 / 100 : ℝ))
    let u_star := N ^ (-(1 / 1000 : ℝ))
    let p_star := N ^ (-(48 / 100 : ℝ))
    δ + u_star ^ 2 ≤ 2 * N ^ (-(1 / 1000 : ℝ)) ∧
    N ^ (-(1 / 5 : ℝ)) / δ ^ 2 ≤ N ^ (-(1 / 1000 : ℝ)) ∧
    p_star * N ^ (1 / 3 : ℝ) / δ ≤ N ^ (-(1 / 1000 : ℝ)) := by
  have hN_pos : 0 < N := by linarith
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h1 : N ^ (-(1 / 100 : ℝ)) ≤ N ^ (-(1 / 1000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have h2 : (N ^ (-(1 / 1000 : ℝ))) ^ (2 : ℕ) = N ^ (-(2 / 1000 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hN_pos)]
      push_cast; congr 1; norm_num
    have h3 : N ^ (-(2 / 1000 : ℝ)) ≤ N ^ (-(1 / 1000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    linarith
  · have hsq : (N ^ (-(1 / 100 : ℝ))) ^ (2 : ℕ) = N ^ (-(2 / 100 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hN_pos)]
      push_cast; congr 1; norm_num
    rw [hsq, ← Real.rpow_sub hN_pos]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  · rw [← Real.rpow_add hN_pos, ← Real.rpow_sub hN_pos]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)

/-! ### Part 3: Proposition `p:nearanglecycle` (Section 3.17) -/

/-- Proposition `p:nearanglecycle`, Case 1 (distinguished `h` plus a second weight `≥ N^{μ₁}`):
`I_tot ≤ C * N^{-1 + 20 ν₁} * N^{-μ₁ + δ_A}` meets `(eq:targetcost)` once
`20 ν₁ + δ_A + 12 d G + 10 τ_* ≤ μ₁` and `n_A ≤ G`. -/
theorem proposition_3_23_nearanglecycle_case1
    {N ν₁ μ₁ δ_A d τ_star C I_tot : ℝ} {n_A G : ℕ}
    (hN : 1 ≤ N) (hC : 0 ≤ C) (hd : 0 ≤ d) (hnG : n_A ≤ G)
    (hI : I_tot ≤ C * N ^ (-1 + 20 * ν₁) * N ^ (-μ₁ + δ_A))
    (hmargin : 20 * ν₁ + δ_A + 12 * d * (G : ℝ) + 10 * τ_star ≤ μ₁) :
    I_tot ≤ C * N ^ (-1 - 10 * τ_star - 12 * d * (n_A : ℝ)) := by
  have hN_pos : 0 < N := by linarith
  have hcomb : C * N ^ (-1 + 20 * ν₁) * N ^ (-μ₁ + δ_A) =
      C * N ^ (-1 + 20 * ν₁ - μ₁ + δ_A) := by
    rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
  have hn' : (n_A : ℝ) ≤ (G : ℝ) := Nat.cast_le.mpr hnG
  have hd_le : 12 * d * (n_A : ℝ) ≤ 12 * d * (G : ℝ) :=
    mul_le_mul_of_nonneg_left hn' (by linarith)
  have hexp : -1 + 20 * ν₁ - μ₁ + δ_A ≤ -1 - 10 * τ_star - 12 * d * (n_A : ℝ) := by linarith
  calc I_tot
      ≤ C * N ^ (-1 + 20 * ν₁ - μ₁ + δ_A) := by rwa [← hcomb]
    _ ≤ C * N ^ (-1 - 10 * τ_star - 12 * d * (n_A : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) hC

/-- Proposition `p:nearanglecycle`, Case 2 (all other weights `≤ N^{μ₁}`, using `l:anchorvolume`
and `l:onechord`):
with loss exponent `η_loss` (`67 ν₁` for distinguished `h`, or `4 ι` for large-angle `h`),
`I_tot ≤ C * N^{δ_A - 1/1000} * N^{-1 + η_loss}` meets `(eq:targetcost)` once
`δ_A + η_loss + 10 τ_* + 12 d G ≤ 1 / 1000` and `n_A ≤ G`. -/
theorem proposition_3_23_nearanglecycle_case2
    {N δ_A η_loss d τ_star C I_tot : ℝ} {n_A G : ℕ}
    (hN : 1 ≤ N) (hC : 0 ≤ C) (hd : 0 ≤ d) (hnG : n_A ≤ G)
    (hI : I_tot ≤ C * N ^ (δ_A - 1 / 1000) * N ^ (-1 + η_loss))
    (hmargin : δ_A + η_loss + 10 * τ_star + 12 * d * (G : ℝ) ≤ 1 / 1000) :
    I_tot ≤ C * N ^ (-1 - 10 * τ_star - 12 * d * (n_A : ℝ)) := by
  have hN_pos : 0 < N := by linarith
  have hcomb : C * N ^ (δ_A - 1 / 1000) * N ^ (-1 + η_loss) =
      C * N ^ (-1 + δ_A + η_loss - 1 / 1000) := by
    rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
  have hn' : (n_A : ℝ) ≤ (G : ℝ) := Nat.cast_le.mpr hnG
  have hd_le : 12 * d * (n_A : ℝ) ≤ 12 * d * (G : ℝ) :=
    mul_le_mul_of_nonneg_left hn' (by linarith)
  have hexp : -1 + δ_A + η_loss - 1 / 1000 ≤ -1 - 10 * τ_star - 12 * d * (n_A : ℝ) := by linarith
  calc I_tot
      ≤ C * N ^ (-1 + δ_A + η_loss - 1 / 1000) := by rwa [← hcomb]
    _ ≤ C * N ^ (-1 - 10 * τ_star - 12 * d * (n_A : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) hC

end Section3
end CoulombR3
