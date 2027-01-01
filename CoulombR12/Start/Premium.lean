import CoulombR12.Start.Chords

/-! The R12 initial rank exponent is η / 100. The old 1/20
allowance would be too expensive on the new marked edges. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open SimpleGraph Reduction Counting Start
namespace CoulombR12.Opening
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 80000
variable {V : Type} [Fintype V] {G D : SimpleGraph V} {n m k g : ℕ}
  {N M R C L A B t r u ζ δ ξ : ℝ} {w : Sym2 V → ℝ} {J : Finset (Sym2 V)}

def rate : ℝ := 0.00000000000000000001
def fee (N y : ℝ) := y * (if N^heavy ≤ y then N^(3*rate) else 1)
lemma rate_pos : 0 < rate := by norm_num [rate]
lemma rate_le : 3*rate ≤ premium := by norm_num [rate,premium]

theorem cost_exponent (g h j l : ℕ) (hz : ζ ≤ rate)
    (hj : 2*j ≤ h) (hg : g ≤ 2*h+l) :
    rate*g + (ζ*j + heavy*l) ≤ (3*rate)*h := by
  have a : 2*(j:ℝ) ≤ h := by exact_mod_cast hj
  have b : (g:ℝ) ≤ 2*h+l := by exact_mod_cast hg
  have t := mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg j)
  unfold heavy rate at *
  linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) l]

omit [Fintype V] in
theorem fee_product (hn : 1 ≤ N) (S : Finset (Sym2 V)) (w : Sym2 V → ℝ) :
    (∏ e ∈ S, fee N (w e)) = (∏ e ∈ S, w e) * N^((3*rate) * (peakSet w N S).card) := by
  unfold fee
  rw [Finset.prod_mul_distrib,←Finset.prod_filter,Finset.prod_const,
    Real.rpow_mul_natCast (by linarith : 0 ≤ N)]
  rfl

theorem tree_cost (hn : 1 ≤ N) (hz : ζ ≤ rate) (nn : ∀ e, 0 ≤ w e)
    (H : G.Subgraph) (g : ℕ)
    (p : 2 * hot w N H ≤ boostCount w N H)
    (q : g ≤ 2 * boostCount w N H + cold w N H) :
    N^(rate*g) * (capFactor (N^ζ) w H * ∏ e ∈ edges H, w e) ≤
      ∏ e ∈ edges (kruskalForest w H), fee N (w e) := by
  have hp : 0 < N := by linarith
  rw [exact_cap (by positivity) w nn,fee_product hn,←mul_assoc,mul_comm _ (N^_)]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun i _ => nn i))
  refine (mul_le_mul_of_nonneg_left (capped_product (ζ:=ζ) hn w nn (chords w H))
    (by positivity : 0 ≤ N^(rate*g))).trans ?_
  rw [←Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hn (cost_exponent _ _ _ _ hz p q)

lemma lower {K : ℕ} (hk : 2 ≤ rate*K) (hd : δ ≤ 1/10) (g : ℕ) :
    1 + δ ≤ rankThreshold K δ g + rate*g := by
  have p : 0 < (K:ℝ) := pos_of_mul_pos_right (by linarith : 0 < rate*K) rate_pos.le
  have e : 2 * ((g:ℝ) / K) ≤ rate*g := by
    rw [← mul_div_assoc,div_le_iff₀ p]
    nlinarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg g)]
  rw [rankThreshold]
  split
  next =>
    have m := mul_le_mul_of_nonneg_right (show 1+δ+1/20 ≤ 2 by linarith)
      (div_nonneg (Nat.cast_nonneg g) p.le)
    rw [mul_div_assoc]
    linarith
  next h =>
    have gk : (K:ℝ) ≤ g := by exact_mod_cast (by omega : K ≤ g)
    have gp : 0 < (g:ℝ) := p.trans_le gk
    have a := Real.log_le_sub_one_of_pos (div_pos gp p)
    have b := (one_le_div p).mpr gk
    norm_num [rankXi]
    linarith
end
end CoulombR12.Opening
