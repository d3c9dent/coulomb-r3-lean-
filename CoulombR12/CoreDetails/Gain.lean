import CoulombR12.CoreDetails.Scale

/-! Lower bounds for the edge products on the retained part and on the exact number of new edges, allowing all six-rank exceptions. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CoreDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph Reduction Reduction.Blocks
variable {V : Type} [Fintype V] {G : SimpleGraph V} {X Y : Finset (Sym2 V)}
    {A J T : G.Subgraph} {w : Sym2 V → ℝ} {N α a b δ : ℝ} {g k m r : ℕ}
attribute [local irreducible] Sync.size

omit [Fintype V] in
theorem fresh (hn : 1 < N) (ha : 0 < a) (hb : 0 < b)
    (num : Y.card = length b r) (few : X.card ≤ 6*r)
    (low : ∀ e ∈ Y, N^(-a) < w e) (high : ∀ e ∈ Y, e ∉ X → N^b < w e) :
    N^(power a b r+3/2) < ∏ e ∈ Y, w e := by
  let S := Y ∩ X
  have sub : S ⊆ Y := Finset.inter_subset_left
  have small : S.card ≤ 6*r := (Finset.card_le_card Finset.inter_subset_right).trans few
  have np := one_pos.trans hn
  let u := fun e => if e ∈ S then -a else b
  have gain : power a b r+3/2 ≤ ∑ e ∈ Y, u e := by
    have x : (S.card:ℝ) ≤ 6*r := by exact_mod_cast small
    have dis : ∑ e ∈ Y \ S, u e = ((Y \ S).card:ℝ)*b := by
      refine (Finset.sum_congr rfl (g:=fun _ => b)
        (fun e he => ite_eq_right (Finset.mem_sdiff.mp he).2)).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
    have meet : ∑ e ∈ S, u e = (S.card:ℝ)*(-a) := by
      refine (Finset.sum_congr rfl (g:=fun _ => -a) (fun e he => ite_eq_left he)).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
    rw [←Finset.sum_sdiff sub,dis,meet,Finset.card_sdiff_of_subset sub,
        Nat.cast_sub (Finset.card_le_card sub),num]
    unfold power
    nlinarith [mul_le_mul_of_nonneg_right x ha.le,mul_le_mul_of_nonneg_right x hb.le]
  have ne : Y.Nonempty := Finset.card_pos.mp (by
    rw [num,length];have := Nat.ceil_pos.mpr (show 0 < 4/b by positivity);omega)
  refine lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hn.le gain) ?_
  rw [GrowDetails.power_sum _ _ np]
  refine Finset.prod_lt_prod_of_nonempty₀ (fun e _ => Real.rpow_pos_of_pos np _) ?_ ne
  intro e he
  unfold u
  split
  · exact low e he
  · exact high e he (fun hx => ‹e ∉ S› (Finset.mem_inter.mpr ⟨he,hx⟩))

lemma initial (hn : 1 < N) (p : ∀ e ∈ A.edgeSet, 0 < w e)
    (neg : loss N w A ≤ 3/2) (sub : T ≤ A) :
    N^(-(3/2:ℝ)) ≤ ∏ e ∈ edges T, w e := by
  have np := one_pos.trans hn
  have h := (loss_mono N w sub).trans neg
  refine (Real.rpow_le_rpow_of_exponent_le hn.le (neg_le_neg h)).trans ?_
  unfold loss
  rw [←Finset.sum_neg_distrib,GrowDetails.power_sum _ _ np]
  apply Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg np.le _)
  intro e he
  exact (rpow_neg_negContrib_le hn w
    (p _ ((Set.Finite.mem_toFinset _).mp (mono_edges sub he)))).trans (min_le_right ..)

end
end CoulombR12.CoreDetails
