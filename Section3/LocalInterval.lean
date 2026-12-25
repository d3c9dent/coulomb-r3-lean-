import Mathlib
import CoulombR3.Section3.PairAnchor

/-!
# Section 3.18: The Interval Test (`s:localinterval`)

Formalizes Proposition 3.24 (`p:interval`, `Coulomb_R3_readable.tex`, lines 4576–4649):
- `proposition_3_24_interval_tree` (Case 1: `A` is a tree, `n_A = 0`):
  combining `Q^2 / w_e ≤ N^{-1 + 4 χ}` (`eq:intervalweight`), charge factor `N^{10 χ}`
  (`eq:intervalcharge`), and time-window integral `≤ C H_ν = C N^{-ν}` yields
  `≤ C N^{-1 + 14 χ - ν} ≤ C N^{-1 - 10 τ_*}`.
- `proposition_3_24_interval_cyclic_a` (Case 2a: `f` on a cycle with `w_f < N^{-α₀}` or
  another edge `≥ N^{μ₁}`): meets `(eq:targetcost)` via gain `N^{-min(α₀, μ₁)}`.
- `proposition_3_24_interval_cyclic_b` (Case 2b: anchor pair + `l:onechord`):
  meets `(eq:targetcost)` via gain `N^{-1/1000}`.
-/

open scoped BigOperators Classical

namespace CoulombR3
namespace Section3

/-- Proposition `p:interval`, Case 1 (`A` is a tree, `n_A = 0`):
with `χ = ν / 1000`, `I_tree ≤ C * N^{-1 + 4 χ} * N^{10 χ} * N^{-ν}` satisfies
`I_tree ≤ C * N^{-1 - 10 τ_*}` once `10 τ_* ≤ (986 / 1000) * ν`. -/
theorem proposition_3_24_interval_tree
    {N ν τ_star C I_tree : ℝ}
    (hN : 1 ≤ N) (hC : 0 ≤ C)
    (hI : I_tree ≤ C * N ^ (-1 + 4 * (ν / 1000)) * N ^ (10 * (ν / 1000)) * N ^ (-ν))
    (hmargin : 10 * τ_star ≤ (986 / 1000 : ℝ) * ν) :
    I_tree ≤ C * N ^ (-1 - 10 * τ_star) := by
  have hN_pos : 0 < N := by linarith
  have hcomb : C * N ^ (-1 + 4 * (ν / 1000)) * N ^ (10 * (ν / 1000)) * N ^ (-ν) =
      C * N ^ (-1 - (986 / 1000 : ℝ) * ν) := by
    rw [mul_assoc, mul_assoc, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    congr 2; ring
  have hexp : -1 - (986 / 1000 : ℝ) * ν ≤ -1 - 10 * τ_star := by linarith
  calc I_tree
      ≤ C * N ^ (-1 - (986 / 1000 : ℝ) * ν) := by rwa [← hcomb]
    _ ≤ C * N ^ (-1 - 10 * τ_star) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) hC

/-- Proposition `p:interval`, Case 2a (`A` is cyclic, `f` on a weak cycle or a second heavy edge):
`I_cyc ≤ C * N^{-1 + 14 χ + λ_* + δ_A + 15 ν₁ - min α₀ μ₁}` meets `(eq:targetcost)` once
`14 χ + λ_* + δ_A + 15 ν₁ + 10 τ_* + 12 d G ≤ min α₀ μ₁` and `n_A ≤ G`. -/
theorem proposition_3_24_interval_cyclic_a
    {N χ lam_star δ_A ν₁ α₀ μ₁ τ_star d C I_cyc : ℝ} {n_A G : ℕ}
    (hN : 1 ≤ N) (hC : 0 ≤ C) (hd : 0 ≤ d) (hnG : n_A ≤ G)
    (hI : I_cyc ≤ C * N ^ (-1 + 14 * χ + lam_star + δ_A + 15 * ν₁ - min α₀ μ₁))
    (hmargin : 14 * χ + lam_star + δ_A + 15 * ν₁ + 10 * τ_star + 12 * d * (G : ℝ) ≤ min α₀ μ₁) :
    I_cyc ≤ C * N ^ (-1 - 10 * τ_star - 12 * d * (n_A : ℝ)) := by
  have hn' : (n_A : ℝ) ≤ (G : ℝ) := Nat.cast_le.mpr hnG
  have hd_le : 12 * d * (n_A : ℝ) ≤ 12 * d * (G : ℝ) :=
    mul_le_mul_of_nonneg_left hn' (by linarith)
  have hexp : -1 + 14 * χ + lam_star + δ_A + 15 * ν₁ - min α₀ μ₁ ≤
      -1 - 10 * τ_star - 12 * d * (n_A : ℝ) := by linarith
  exact le_trans hI (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) hC)

/-- Proposition `p:interval`, Case 2b (`A` is cyclic, anchor pair + `l:onechord`):
`I_cyc ≤ C * N^{-1 + 14 χ + λ_* + δ_A + 60 ν₁ - 1/1000}` meets `(eq:targetcost)` once
`14 χ + λ_* + δ_A + 60 ν₁ + 10 τ_* + 12 d G ≤ 1/1000` and `n_A ≤ G`. -/
theorem proposition_3_24_interval_cyclic_b
    {N χ lam_star δ_A ν₁ τ_star d C I_cyc : ℝ} {n_A G : ℕ}
    (hN : 1 ≤ N) (hC : 0 ≤ C) (hd : 0 ≤ d) (hnG : n_A ≤ G)
    (hI : I_cyc ≤ C * N ^ (-1 + 14 * χ + lam_star + δ_A + 60 * ν₁ - 1 / 1000))
    (hmargin : 14 * χ + lam_star + δ_A + 60 * ν₁ + 10 * τ_star + 12 * d * (G : ℝ) ≤ 1 / 1000) :
    I_cyc ≤ C * N ^ (-1 - 10 * τ_star - 12 * d * (n_A : ℝ)) := by
  have hn' : (n_A : ℝ) ≤ (G : ℝ) := Nat.cast_le.mpr hnG
  have hd_le : 12 * d * (n_A : ℝ) ≤ 12 * d * (G : ℝ) :=
    mul_le_mul_of_nonneg_left hn' (by linarith)
  have hexp : -1 + 14 * χ + lam_star + δ_A + 60 * ν₁ - 1 / 1000 ≤
      -1 - 10 * τ_star - 12 * d * (n_A : ℝ) := by linarith
  exact le_trans hI (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) hC)

end Section3
end CoulombR3
