import CoulombR12.Exceptional.Witness

/-! Quantitative estimate for the projection of a two-variable hit set.
The time variable is eliminated directly by the large relative velocity. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

variable {D : ℝ} {l : Launch} {v : R3} {Z : ℝ → R3} {I : Set ℝ} {S : Set R3}
variable {z z' : PhasePoint} {x w : R3} {b : ℝ}
attribute [local irreducible] Density.move
namespace Rank
variable {M : ℝ} {Y : Piece} {j y : R3} {J : Set ℝ}

def remainder (M p x y : ℝ) := M * (p + (x+y+p^(0.45:ℝ))*(x+y))

def Accurate (p M : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ p^(0.01:ℝ) → y ≤ p^(0.44:ℝ) →
    p^(0.001:ℝ)*x ≤ remainder M p x y + M*y →
    p^(0.431:ℝ)*y ≤ 2*M*remainder M p x y → y ≤ p^(0.555:ℝ)

lemma mono {α β : ℝ} (pp : 0 < p) (pu : p ≤ 1) (ab : α ≤ β) :
    p^β ≤ p^α := Real.rpow_le_rpow_of_exponent_ge pp pu ab

lemma first_absorb {x y : ℝ} (mn : 0 ≤ M) (pp : 0 < p) (pu : p ≤ 1)
    (ux : x ≤ p^(0.01:ℝ)) (uy : y ≤ p^(0.44:ℝ)) (xn : 0 ≤ x) (yn : 0 ≤ y)
    (small : 6*M*p^(0.01:ℝ) ≤ p^(0.001:ℝ)) (lower : p^(0.555:ℝ) ≤ y)
    (pivot : p^(0.001:ℝ)*x ≤ remainder M p x y + M*y) :
    x+y ≤ (4*M+2)*p^(-0.001:ℝ)*y := by
  have py : p ≤ y := by
    simpa only [Real.rpow_one] using (mono pp pu (by norm_num : (0.555:ℝ) ≤ 1)).trans lower
  have a : x+y+p^(0.45:ℝ) ≤ 3*p^(0.01:ℝ) := by
    linarith only [ux,uy,mono pp pu (by norm_num : (0.01:ℝ) ≤ 0.44),
      mono pp pu (by norm_num : (0.01:ℝ) ≤ 0.45)]
  have k : 2*M*(x+y+p^(0.45:ℝ)) ≤ p^(0.001:ℝ) := by
    linarith only [small,mul_le_mul_of_nonneg_left a mn]
  have e := mul_le_mul_of_nonneg_right k (add_nonneg xn yn)
  have b := mul_le_mul_of_nonneg_right
    (Real.rpow_le_one pp.le pu (by norm_num : (0:ℝ) ≤ 0.001)) yn
  rw [Real.rpow_neg pp.le,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  unfold remainder at pivot
  linarith only [pivot,e,b,mul_le_mul_of_nonneg_left py mn]

lemma second_absorb {x y : ℝ} (mn : 0 ≤ M) (pp : 0 < p) (pu : p ≤ 1)
    (uy : y ≤ p^(0.44:ℝ)) (xn : 0 ≤ x) (yn : 0 ≤ y)
    (small : (4*M+2)*p^(0.439:ℝ) ≤ p^(0.438:ℝ))
    (lower : p^(0.555:ℝ) ≤ y) (narrow : x+y ≤ (4*M+2)*p^(-0.001:ℝ)*y) :
    remainder M p x y ≤ M*(1+2*(4*M+2))*p^(0.437:ℝ)*y := by
  have h : x+y ≤ p^(0.438:ℝ) := by
    refine narrow.trans ((mul_le_mul_of_nonneg_left uy (by positivity)).trans ?_)
    rw [mul_assoc,←Real.rpow_add pp,show (-0.001:ℝ)+0.44=0.439 by norm_num]
    exact small
  have a : x+y+p^(0.45:ℝ) ≤ 2*p^(0.438:ℝ) := by
    linarith only [h,mono pp pu (by norm_num : (0.438:ℝ) ≤ 0.45)]
  have b : p ≤ p^(0.437:ℝ)*y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lower (by positivity))
    rw [←Real.rpow_add pp]
    simpa using mono pp pu (by norm_num : (0.437:ℝ) + 0.555 ≤ 1)
  have k := mul_le_mul a narrow (add_nonneg xn yn) (by positivity)
  have id : 2*p^(0.438:ℝ)*((4*M+2)*p^(-0.001:ℝ)*y) =
      2*(4*M+2)*p^(0.437:ℝ)*y := by
    rw [show (0.437:ℝ) = 0.438+(-0.001) by norm_num,Real.rpow_add pp]
    ring
  rw [id] at k
  unfold remainder
  exact (mul_le_mul_of_nonneg_left (add_le_add b k) mn).trans_eq (by ring)

theorem accuracy (mn : 0 ≤ M) : ∀ᶠ p : ℝ in 𝓝[>] 0, Accurate p M := by
  have e₁ := scale_small (by norm_num : (0.001:ℝ)<0.01) (6*M) zero_lt_one
  have e₂ := scale_small (by norm_num : (0.438:ℝ)<0.439) (4*M+2) zero_lt_one
  have e₃ := scale_small (by norm_num : (0.431:ℝ)<0.437) (2*M*(M*(1+2*(4*M+2)))) zero_lt_one
  filter_upwards [e₁,e₂,e₃,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with p h₁ h₂ h₃ hp hu x y xn yn ux uy pivot area
  have pp : 0 < p := hp
  have pu : p ≤ 1 := (show p < 1 from hu).le
  rw [one_mul] at h₁ h₂ h₃
  by_contra! lower
  have z := first_absorb mn pp pu ux uy xn yn h₁.le lower.le pivot
  have b := second_absorb mn pp pu uy xn yn h₂.le lower.le z
  have a := area.trans (mul_le_mul_of_nonneg_left b (by positivity))
  exact (mul_lt_mul_of_pos_right h₃ ((Real.rpow_pos_of_pos pp _).trans lower)).not_ge
    (a.trans_eq (by ring))

end Rank
end Exceptional
end
end CoulombR12
