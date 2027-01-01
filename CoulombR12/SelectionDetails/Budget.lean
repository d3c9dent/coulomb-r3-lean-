import CoulombR12.SelectionDetails.Plain

/-! Use the extension and deletion shifts at their separate exponents. The extra test contributes N^(-9). -/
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

def fee (R n : ℕ) (x y : ℝ) :=
  ((R:ℝ)+1)*((((n:ℝ)+1)*2^n)*(((R:ℝ)+1)*x) + ((n:ℝ)+1)^2*(y+y))

/-- Section2.cost_bound29 with two separate budgets. -/
lemma budget (F : Finset (Sym2 V)) (A : G.Subgraph) (R n : ℕ) (a : ℕ → ℝ)
    (W : Graph → ℝ) (T : ℕ → ℕ → ℝ) (s : ℕ → ℝ) {x y : ℝ} (hx : 0 ≤ x)
    (hz : 0 < selectionZ F A R a W)
    (fwd : ∀ g ≤ R, ∀ j, g+j ≤ R →
      a g * (specifiedRankSum F A W (g+j) / T g j) ≤ x * selectionZ F A R a W)
    (rev : ∀ g ≤ R, ∀ i : ℕ, 1 ≤ i → i ≤ 2 →
      a g * s g * specifiedRankSumInt F A W (g-i) ≤ y * selectionZ F A R a W) :
    selectionBound F A R n a W T s ≤ fee R n x y := by
  let Z := selectionZ F A R a W
  let b := ((n:ℝ)+1)*2^n*(((R:ℝ)+1)*x)+((n:ℝ)+1)^2*(y+y)
  unfold selectionBound
  rw [one_div,inv_mul_le_iff₀ hz]
  refine le_trans (b:=∑ _g ∈ Finset.range (R+1), b * Z) (Finset.sum_le_sum ?_) ?_
  · intro g hg
    have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg)
    have a1 := rev g h 1 le_rfl (by decide)
    have a2 := rev g h 2 (by decide) le_rfl
    norm_num only [Nat.cast_one,Nat.cast_ofNat] at a1 a2
    have sum : a g * (∑ j ∈ Finset.range (R-g+1), specifiedRankSum F A W (g+j) / T g j) ≤
        ((R:ℝ)+1)*(x*Z) := by
      rw [Finset.mul_sum]
      refine le_trans (b:=∑ _j ∈ Finset.range (R-g+1), x*Z) (Finset.sum_le_sum ?_) ?_
      · intro j hj
        exact fwd g h j (by have := Finset.mem_range.mp hj; omega)
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hx hz.le)
      exact_mod_cast (show R-g+1 ≤ R+1 by omega)
    have b1 := mul_le_mul_of_nonneg_left sum (show 0 ≤ ((n:ℝ)+1)*2^n by positivity)
    have b2 := mul_le_mul_of_nonneg_left (add_le_add a1 a2) (sq_nonneg ((n:ℝ)+1))
    unfold b
    dsimp [Z] at *
    linarith only [b1,b2]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  unfold fee
  dsimp [b,Z]
  exact le_of_eq (by ring)

lemma steep {N a z Z : ℝ} (hn : 1 < N) (ha : a ≤ N)
    (hz : z ≤ N^(-60:ℝ)) (hz0 : 0 ≤ z) (hZ : N^(-30:ℝ) ≤ Z) :
    a * (z / N^(-20:ℝ)) ≤ N^(-9:ℝ)*Z := by
  have np : 0 < N := by linarith
  refine le_trans (mul_le_mul ha (div_le_div_of_nonneg_right hz (by positivity))
    (div_nonneg hz0 (by positivity)) np.le) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ (by positivity))
  rw [← Real.rpow_sub np,← Real.rpow_add np]
  calc
    _ = N^((1:ℝ)+(-60 - -20)) := by rw [Real.rpow_add np,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)

end
end CoulombR12.SelectionDetails
