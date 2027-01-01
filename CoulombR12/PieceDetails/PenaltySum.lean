import CoulombR12.PieceDetails.Price

/-! The price of removing all piece penalties for a tree of bounded size, with the quantifiers B, c, N in that order. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PieceDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph

variable {V : Type*} {A B C D : Finset (Sym2 V)} {r x y : V} {g : ℕ}

variable [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "Graph" => ConnStampedSubgraph G (Fin m)
variable {X Y Z : ConnStampedSubgraph G (Fin m)} {L : List (ConnStampedSubgraph G (Fin m))}

variable {c₀ B₀ u : ℝ}

def coefficient (c₀ B₀ u : ℝ) := 1/(c₀^2*u)+4*u/B₀^2

lemma one_price (hu : 0 < u) (X : Graph) :
    penaltyS c₀ B₀ u X.1 ≤ coefficient c₀ B₀ u * (edgeCount X.1:ℝ)^2 := by
  have a := pow_le_pow_left₀ (stampVariation_nonneg X.1) (stampVariation_le_two_mul_edgeCount X.1) 2
  unfold penaltyS coefficient
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a hu.le) (sq_nonneg B₀)
  exact (add_le_add_right h _).trans (le_of_eq (by ring))

lemma all_price (hc : 0 < c₀) (hb : 0 < B₀) (hu : 0 < u)
    (L : List (ConnStampedSubgraph G (Fin m))) :
    (L.map fun J => penaltyS c₀ B₀ u J.1).sum ≤
      coefficient c₀ B₀ u * ((L.map fun J => edgeCount J.1).sum:ℝ)^2 := by
  induction L with
  | nil => simp
  | cons J L ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    refine (add_le_add (one_price hu J) ih).trans ?_
    rw [←mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by unfold coefficient;positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (edgeCount J.1))
      (Nat.cast_nonneg (α:=ℝ) (L.map fun I => edgeCount I.1).sum)]

theorem penalty (h : Decomp X L) (hc : 0 < c₀) (hb : 0 < B₀) (hu : 0 < u)
    {k : ℕ} (hk : edgeCount X.1 ≤ k) :
    (L.map fun J => penaltyS c₀ B₀ u J.1).sum ≤
      (k:ℝ)^2 / (c₀^2*u) + 4*u*(k:ℝ)^2/B₀^2 := by
  have a := all_price hc hb hu L
  rw [size_sum h] at a
  refine a.trans ?_
  calc
    _ ≤ coefficient c₀ B₀ u * (k:ℝ)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) _)
        (by unfold coefficient;positivity)
    _ = _ := by unfold coefficient;ring

theorem remove (k : ℕ) {δ δ' : ℝ} (h : δ < δ') :
    ∀ᶠ B : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
      (k:ℝ)^2/(c^2*Real.log N) + 4*Real.log N*(k:ℝ)^2/B^2 ≤
        (δ'-δ)/2*Real.log N := by
  have hd : 0 < (δ'-δ)/2 := by linarith
  filter_upwards [eventually_gt_atTop 0,large_square29 hd (8*(k:ℝ)^2)] with B hb hB
  intro c hc
  filter_upwards [eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually (large_square29 (mul_pos hd (sq_pos_of_pos hc)) (2*(k:ℝ)^2))]
    with N hn hN
  exact penalty_exponent_le (by positivity) hc hb hd (Real.log_pos hn) hB hN

end
end CoulombR12.PieceDetails
