import CoulombR12.PaperPowers.Ranks

/-! Sharp separation of the two global rank indices. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PaperPowers
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open CoulombR3.Section4.Rates (below linear coarseRank lastRank positive)
open CoulombR12.Tree (d₀ μ₀ μ₁ ι₀)
attribute [local irreducible] firstRank Sync.size Coordinates.Range.g Coordinates.Range.R
  Pins.Powers.wide Pins.Powers.fine Scales.levels
variable {K G R J₀ i j : ℕ} {δ δ' lam α ψ ε τ ν e : ℝ}

/-- Strict spacing of the cutoffs as stated immediately after (eq:threshold). -/
theorem separation (h : 10 ≤ K) (p : 0 < δ) (u : δ < 1/10) :
    let G := coarseRank h δ
    let R := lastRank h δ
    5*K < G ∧ 10*G < R ∧ -31 < rankThreshold K δ G ∧
      -(1/10:ℝ) < rankThreshold K δ (5*K) := by
  intro G R
  have anti : StrictAnti (rankThreshold K δ) := strictAnti_nat_of_succ_lt
    fun j => sub_pos.mp (rank_step29 h p u j).1
  have hg : rankThreshold K δ G ≤ -30 := (first_spec _ _ _).1
  have hr : rankThreshold K δ R ≤ -64 := (first_spec _ _ _).1
  have kp : (10:ℝ) ≤ K := by exact_mod_cast h
  have k0 : (0:ℝ) < K := by linarith
  have a : -(1/10:ℝ) < rankThreshold K δ (5*K) := by
    rw [rankThreshold_eq_top K (by omega) _ _ (by omega),Nat.cast_mul,
      Nat.cast_ofNat,mul_div_cancel_right₀ _ k0.ne']
    unfold rankXi
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
  have g : 5*K < G := by
    by_contra! b
    linarith only [a,hg,anti.antitone b]
  have b : -31 < rankThreshold K δ G := by
    have d := (rank_step29 h p u (G-1)).2
    rw [Nat.sub_add_cancel (by omega)] at d
    have q := (first_spec (K:=K) (by omega) δ (-30)).2 (G-1) (by change G-1 < G;omega)
    have c : 3/2/(K:ℝ) ≤ 1 := (div_le_one k0).mpr (by linarith)
    linarith only [q,d,c]
  refine ⟨g,?_,b,a⟩
  have x : -64 < rankThreshold K δ (10*G) := by
    have gp : (0:ℝ) < G := Nat.cast_pos.mpr (by omega)
    rw [rankThreshold_eq_top K (by omega) _ _ (by omega),Nat.cast_mul,Nat.cast_ofNat,
      mul_div_assoc,Real.log_mul (by norm_num) (div_pos gp k0).ne']
    rw [rankThreshold_eq_top K (by omega) δ G (by omega)] at b
    unfold rankXi at b ⊢
    linarith only [b,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  exact lt_of_not_ge fun l => (not_lt_of_ge (le_trans (anti.antitone l) hr)) x

end
end CoulombR12.PaperPowers
