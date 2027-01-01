import CoulombR12.FlightDetails.Affine

/-! Explicit quadratic remainder and two simultaneous small constants in the endpoint proof. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FlightDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

open Directional (Nonnegative Arc score splice)
open Variation (Flight line line_arc slope at_left at_right cost cost_nn)
variable {f u j : ℝ → R3} {h : ℝ}

open Returns (growth growth_pos growth_one)
def budget (P : Density T) (d B : ℝ) :=
  cost P d*(B+1)^2 + P.M*B^2

lemma affine_error (F : Flight P f u j a b) (p : 0 ≤ h) (e : b+h ≤ T)
    (d₀ : 0 < d) (len : d ≤ b-a) (hl : h ≤ 1) (el : ε ≤ 1)
    (small : ‖f b‖ ≤ ε*h) (B : ℝ) (uB : ‖u b‖ ≤ B) :
    patched P f u a b h ≤
      -h * ‖u b‖^2 + ε*h*B + h^2 * budget P d B := by
  have t := F.ha.trans (F.lt.le.trans F.hb)
  have m := cost_nn P d t
  have ub := (norm_nonneg _).trans uB
  have kz : ‖(-h) • u b - f b‖ ≤ h*(B+1) := by
    apply (norm_sub_le ..).trans
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg p,mul_add,mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_left uB p)
      (small.trans (mul_le_of_le_one_left p el))
  have kz₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) kz 2) m
  have hz : P.M*h^3*‖u b‖^2 ≤ h^2*(P.M*B^2) := by
    calc
      _ ≤ P.M*h^2*B^2 := by
        have q : h^3 ≤ h^2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hl
        have a := P.m_nonneg
        gcongr
      _ = _ := by ring
  have fz := (abs_le.mp ((abs_real_inner_le_norm (f b) (u b)).trans
    (mul_le_mul small uB (norm_nonneg _) ((norm_nonneg _).trans small)))).1
  apply (patch_bound F p e d₀ len).trans
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,budget]
  linarith only [kz₂,hz,fz]

lemma small_constants (P : Density T) (tn : 0 ≤ T) (d : ℝ) :
    ∃ ε h₀ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ε * growth P < 1 ∧
      ε * growth P + h₀ * budget P d (growth P) < (growth P)⁻¹ ^ 2 := by
  let B := growth P
  let C := budget P d B
  have bp : 0 < B := growth_pos P
  have cp : 0 ≤ C := add_nonneg (mul_nonneg (cost_nn P d tn) (sq_nonneg _))
    (mul_nonneg P.m_nonneg (sq_nonneg _))
  let u := min (1:ℝ) (B⁻¹^2)
  have up : 0 < u := by unfold u; positivity
  let δ := min (1:ℝ) (u/(B+C+1))
  have dp : 0 < δ := by unfold δ; positivity
  have dl : δ ≤ 1 := min_le_left ..
  have k := (le_div_iff₀ (show 0 < B+C+1 by positivity)).mp
    (show δ ≤ u/(B+C+1) from min_le_right ..)
  change ∃ ε h₀ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
    ε * B < 1 ∧ ε * B + h₀ * C < B⁻¹^2
  refine ⟨δ,δ,dp,dl,dp,dl,?_,?_⟩
  · linarith only [dp,k,mul_nonneg dp.le cp,show u ≤ 1 from min_le_left ..]
  linarith only [dp,k,show u ≤ B⁻¹^2 from min_le_right ..]

end
end CoulombR12.FlightDetails
