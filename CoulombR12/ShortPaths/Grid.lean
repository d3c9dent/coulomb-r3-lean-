import CoulombR12.ShortPaths.One

/-! The cardinality estimate uses the exact dyadic list and a fixed logarithm coefficient, before choosing endpoints. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ShortPaths
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Fan
open scoped Initial
variable {B : IntervalBackground} {s b N K D L R : ℝ} {J : Set ℝ} {k : ℕ}
    {X Y Z : ℝ → PhasePoint} {ι : Type} {Q : ι → ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

def countFactor := (Real.log 2)⁻¹ + 2

lemma count_pos : 0 < countFactor := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold countFactor
  positivity

theorem grids (hn : 3 ≤ N) :
    ∃ (n : ℕ) (Q : Option (Fin n) → ℝ), Grid (Fan.scale N) Q ∧
      (Fintype.card (Option (Fin n)) : ℝ) ≤ countFactor * Real.log N := by
  have h1 : 1 ≤ N := by linarith
  have np := zero_lt_one.trans_le h1
  have bp : 0 < Fan.scale N := Real.rpow_pos_of_pos np _
  have bu := Fan.scale_le_one h1
  obtain ⟨n,Q,eq,hq,cover,sum,_⟩ := fan_edge_dyadic_scales bp bu
  refine ⟨n,Q,⟨hq,cover,sum⟩,?_⟩
  have rp := Real.sqrt_pos.mpr bp
  have ru : Real.sqrt (Fan.scale N) ≤ 1 := by simpa using Real.sqrt_le_sqrt bu
  have h : 1/Real.sqrt (Fan.scale N) ≤ N := by
    rw [one_div, PathDetails.root np,←Real.rpow_neg np.le]
    exact Real.rpow_le_self_of_one_le h1
      (by unfold PathDetails.fanExp; linarith [γ₀_pos])
  have lp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have r : Real.logb 2 (1/Real.sqrt (Fan.scale N)) ≤ Real.log N / Real.log 2 :=
    div_le_div_of_nonneg_right (Real.log_le_log (by positivity) h) lp.le
  have l : 0 ≤ Real.logb 2 (1/Real.sqrt (Fan.scale N)) :=
    div_nonneg (Real.log_nonneg ((one_le_div rp).mpr ru)) lp.le
  have f := (Nat.floor_le l).trans r
  rw [Fintype.card_option,Fintype.card_fin,eq,countFactor,add_mul,←div_eq_inv_mul]
  push_cast
  linarith [one_lt_log_of_three_le hn]

lemma assignments [Fintype ι] (k : ℕ)
    (bound : (Fintype.card ι : ℝ) ≤ countFactor * Real.log N) :
    (Fintype.card (Fin (k+1) → ι) : ℝ) ≤ countFactor^(k+1) * Real.log N ^ (k+1) := by
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,←mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) bound _

end
end CoulombR12.ShortPaths
