import CoulombR12.Wide.Minor

/-! Narrowing on a two-coordinate slice. The pivot and the second direction have different mesh sizes. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Wide
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
open Exceptional Returns
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
open Rectangular
variable {X B : R3 →L[ℝ] R3} {j g u : R3} {f : R3 →L[ℝ] ℝ}
  {D : ℝ} {l : Launch} {Y : Piece} {I J : Set ℝ} {e : Site}

open Exceptional.Rank (remainder mono)
def Accurate (p M : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ p^(0.005:ℝ) → y ≤ p^(0.44:ℝ) →
    p^(0.002:ℝ)*x ≤ remainder M p x y + M*y →
    p^(0.433:ℝ)*y ≤ 2*M*remainder M p x y → y ≤ p^(0.56:ℝ)

lemma first_absorb {x y : ℝ} (mn : 0 ≤ M) (pp : 0 < p) (pu : p ≤ 1)
    (ux : x ≤ p^(0.005:ℝ)) (uy : y ≤ p^(0.44:ℝ)) (xn : 0 ≤ x) (yn : 0 ≤ y)
    (small : 6*M*p^(0.005:ℝ) ≤ p^(0.002:ℝ)) (lower : p^(0.56:ℝ) ≤ y)
    (pivot : p^(0.002:ℝ)*x ≤ remainder M p x y + M*y) :
    x+y ≤ (4*M+2)*p^(-0.002:ℝ)*y := by
  have py : p ≤ y := by
    simpa only [Real.rpow_one] using (mono pp pu (by norm_num : (0.56:ℝ) ≤ 1)).trans lower
  have a : x+y+p^(0.45:ℝ) ≤ 3*p^(0.005:ℝ) := by
    linarith only [ux,uy,mono pp pu (by norm_num : (0.005:ℝ) ≤ 0.44),
      mono pp pu (by norm_num : (0.005:ℝ) ≤ 0.45)]
  have k : 2*M*(x+y+p^(0.45:ℝ)) ≤ p^(0.002:ℝ) := by
    linarith only [small,mul_le_mul_of_nonneg_left a mn]
  have e := mul_le_mul_of_nonneg_right k (add_nonneg xn yn)
  have b := mul_le_mul_of_nonneg_right
    (Real.rpow_le_one pp.le pu (by norm_num : (0:ℝ) ≤ 0.002)) yn
  rw [Real.rpow_neg pp.le,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  unfold remainder at pivot
  linarith only [pivot,e,b,mul_le_mul_of_nonneg_left py mn]

lemma second_absorb {x y : ℝ} (mn : 0 ≤ M) (pp : 0 < p) (pu : p ≤ 1)
    (uy : y ≤ p^(0.44:ℝ)) (xn : 0 ≤ x) (yn : 0 ≤ y)
    (small : (4*M+2)*p^(0.438:ℝ) ≤ p^(0.437:ℝ))
    (lower : p^(0.56:ℝ) ≤ y) (narrow : x+y ≤ (4*M+2)*p^(-0.002:ℝ)*y) :
    remainder M p x y ≤ M*(1+2*(4*M+2))*p^(0.435:ℝ)*y := by
  have h : x+y ≤ p^(0.437:ℝ) := by
    refine narrow.trans ((mul_le_mul_of_nonneg_left uy (by positivity)).trans ?_)
    rw [mul_assoc,←Real.rpow_add pp,show (-0.002:ℝ)+0.44=0.438 by norm_num]
    exact small
  have a : x+y+p^(0.45:ℝ) ≤ 2*p^(0.437:ℝ) := by
    linarith only [h,mono pp pu (by norm_num : (0.437:ℝ) ≤ 0.45)]
  have b : p ≤ p^(0.435:ℝ)*y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lower (by positivity))
    rw [←Real.rpow_add pp]
    simpa using mono pp pu (by norm_num : (0.435:ℝ) + 0.56 ≤ 1)
  have k := mul_le_mul a narrow (add_nonneg xn yn) (by positivity)
  have id : 2*p^(0.437:ℝ)*((4*M+2)*p^(-0.002:ℝ)*y) =
      2*(4*M+2)*p^(0.435:ℝ)*y := by
    rw [show (0.435:ℝ) = 0.437+(-0.002) by norm_num,Real.rpow_add pp]
    ring
  rw [id] at k
  unfold remainder
  exact (mul_le_mul_of_nonneg_left (add_le_add b k) mn).trans_eq (by ring)

theorem accuracy (mn : 0 ≤ M) : ∀ᶠ p : ℝ in 𝓝[>] 0, Accurate p M := by
  have e₁ := scale_small (by norm_num : (0.002:ℝ)<0.005) (6*M) zero_lt_one
  have e₂ := scale_small (by norm_num : (0.437:ℝ)<0.438) (4*M+2) zero_lt_one
  have e₃ := scale_small (by norm_num : (0.433:ℝ)<0.435) (2*M*(M*(1+2*(4*M+2)))) zero_lt_one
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

theorem goodPair.narrow (h : goodPair p j y) (a : Accurate p M) (bj : ‖j‖ ≤ M) (by' : ‖y‖ ≤ M)
    {r t : ℝ} (ut : |t| ≤ p^(0.005:ℝ)) (ur : |r| ≤ p^(0.44:ℝ))
    (e : ‖t • j + r • y‖ ≤ remainder M p |t| |r|) :
    |r| ≤ p^(0.56:ℝ) := by
  obtain ⟨lo,f,hf,m⟩ := h
  refine a _ _ (abs_nonneg _) (abs_nonneg _) ut ur ?_ ?_
  · have b := sub_le_iff_le_add.mp (norm_sub_le_norm_add (t • j) (r • y))
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at b
    rw [mul_comm _ |t|,mul_comm M]
    exact (mul_le_mul_of_nonneg_left lo (abs_nonneg _)).trans
      (b.trans (add_le_add e (mul_le_mul_of_nonneg_left by' (abs_nonneg _))))
  have k := minor_bound hf j (t • j + r • y)
  rw [map_add,map_smul,map_smul,minor_self,smul_zero,zero_add,norm_smul,Real.norm_eq_abs] at k
  rw [mul_comm _ |r|]
  exact (mul_le_mul_of_nonneg_left m (abs_nonneg _)).trans (k.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left bj (by norm_num)) e (norm_nonneg _)
      (mul_nonneg (by norm_num) ((norm_nonneg _).trans bj))))

def ExactLine (p M : ℝ) : Prop := ∀ x : ℝ, 0 ≤ x → x ≤ p^(0.005:ℝ) →
  p^(0.002:ℝ)*x ≤ remainder M p x 0 → x ≤ p^(0.997:ℝ)

theorem exact_line (mn : 0 ≤ M) : ∀ᶠ p : ℝ in 𝓝[>] 0, ExactLine p M := by
  filter_upwards [scale_small (by norm_num : (0.002:ℝ)<0.005) (4*M) zero_lt_one,
    scale_small (by norm_num : (0.999:ℝ)<1) (2*M) zero_lt_one,
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with p i h b u x xn xs w
  have pp : 0 < p := b
  have pu : p ≤ 1 := (show p < 1 from u).le
  rw [one_mul] at i h
  rw [Real.rpow_one] at h
  have a : 2*M*(x+p^(0.45:ℝ)) ≤ p^(0.002:ℝ) := by
    have q := mono pp pu (by norm_num : (0.005:ℝ) ≤ 0.45)
    linarith only [i,mul_le_mul_of_nonneg_left q mn,mul_le_mul_of_nonneg_left xs mn]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos pp (0.002:ℝ))
  rw [← Real.rpow_add pp,show (0.002:ℝ)+0.997=0.999 by norm_num]
  unfold remainder at w
  linarith only [h,w,mul_le_mul_of_nonneg_right a xn]

end
end CoulombR12.Wide
