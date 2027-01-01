import CoulombR12.SelectionDetails.Budget

/-! The exact selection-cost majorant tends to zero. The factor C_R is explicit. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SelectionDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m K R n q : ℕ}
  {N δ α ε c B L : ℝ}
local notation "Graph" => ConnStampedSubgraph G (Fin m)

def majorant (n : ℕ) (N ε b : ℝ) : ℝ :=
  ((n:ℝ)+1)*2^n*(N^(-ε)+N^(-9:ℝ))+((n:ℝ)+1)^2*N^(-b)

def constant (R : ℕ) : ℝ := ((R:ℝ)+1)^2 + 2*((R:ℝ)+1)

lemma fee_le (R n : ℕ) (hN : 0 < N) (ε b : ℝ) :
    fee R n (N^(-ε)+N^(-9:ℝ)) (N^(-b)) ≤ constant R * majorant n N ε b := by
  unfold fee majorant constant
  have a : 0 ≤ 2*((R:ℝ)+1)*(((n:ℝ)+1)*2^n*(N^(-ε)+N^(-9:ℝ))) := by positivity
  have u : 0 ≤ ((R:ℝ)+1)^2*(((n:ℝ)+1)^2*N^(-b)) := by positivity
  linarith only [a,u]

lemma count (hc : 0 < c) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ N : ℝ in atTop, (⌊300*c*Real.log N⌋₊:ℝ)+1 ≤ N^p := by
  filter_upwards [eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (isLittleO_log_rpow_atTop hp).bound (show 0 < 1/(300*c+1) by positivity)] with N hn hl h
  have np : 0 < N := by linarith
  have lp := Real.log_pos hn
  have fn : (⌊300*c*Real.log N⌋₊:ℝ) ≤ 300*c*Real.log N := Nat.floor_le (by positivity)
  simp only [Real.norm_eq_abs,abs_of_pos lp,abs_of_pos (Real.rpow_pos_of_pos np _)] at h
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at h
  linarith

lemma cost_piece {b : ℝ} (he : 0 < ε) (hu : ε ≤ 9) (hb : 0 < b)
    (hc : 0 < c) (hc' : 300*c*Real.log 2 < ε/2) :
    ∀ᶠ N : ℝ in atTop, majorant ⌊300*c*Real.log N⌋₊ N ε b ≤
      2*N^(-(ε/4))+N^(-(b/2)) := by
  filter_upwards [eventually_gt_atTop 1,count hc (div_pos he (show (0:ℝ)<4 by norm_num)),
    count hc (div_pos hb (show (0:ℝ)<4 by norm_num))] with N hn ne nb
  let n := ⌊300*c*Real.log N⌋₊
  have np : 0 < N := by linarith
  have lp := Real.log_pos hn
  have fn : (n:ℝ) ≤ 300*c*Real.log N := Nat.floor_le (by positivity)
  have n2 : (2:ℝ)^n ≤ N^(ε/2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.rpow_def_of_pos np]
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left fn (Real.log_pos (by norm_num : (1:ℝ)<2)).le,
      mul_lt_mul_of_pos_right hc' lp]
  have a : N^(-ε)+N^(-9:ℝ) ≤ 2*N^(-ε) := by
    linarith only [Real.rpow_le_rpow_of_exponent_le hn.le (show (-9:ℝ) ≤ -ε by linarith)]
  unfold majorant
  apply add_le_add
  · have k := mul_le_mul ne n2 (by positivity) (by positivity)
    refine (mul_le_mul k a (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add np,mul_left_comm _ (2:ℝ),← Real.rpow_add np]
    exact le_of_eq (by ring_nf)
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) nb 2)
      (Real.rpow_pos_of_pos np (-b)).le).trans ?_
    rw [sq,← Real.rpow_add np,←Real.rpow_add np]
    exact le_of_eq (by ring_nf)

theorem negligible (R : ℕ) {b : ℝ} (he : 0 < ε) (hu : ε ≤ 9) (hb : 0 < b)
    (hc : 0 < c) (hc' : 300*c*Real.log 2 < ε/2) :
    Tendsto (fun N : ℝ => constant R * majorant ⌊300*c*Real.log N⌋₊ N ε b) atTop (𝓝 0) := by
  have t : Tendsto (fun N : ℝ => constant R * (2*N^(-(ε/4))+N^(-(b/2)))) atTop (𝓝 0) := by
    simpa using ((((tendsto_rpow_neg_atTop (div_pos he (show (0:ℝ)<4 by norm_num))).const_mul
      2).add (tendsto_rpow_neg_atTop (div_pos hb (show (0:ℝ)<2 by norm_num)))).const_mul
        (constant R))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
  · filter_upwards [eventually_gt_atTop 0] with N hn
    dsimp [majorant,constant]
    positivity
  · filter_upwards [cost_piece he hu hb hc hc'] with N hn
    exact mul_le_mul_of_nonneg_left hn (by unfold constant;positivity)

end
end CoulombR12.SelectionDetails
