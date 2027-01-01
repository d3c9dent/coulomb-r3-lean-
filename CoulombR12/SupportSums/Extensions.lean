import CoulombR12.SupportSums.Price

/-! An injection of admissible stamped supports into the actual extension sum. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SupportSums
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    {M c B N ε C : ℝ} {n j k : ℕ} {w : Sym2 V → ℝ} {wl : Sym2 V → Fin m → ℝ}
    {H : ExteriorStamp G m} {F : Finset (Sym2 V)}

variable (hc : 0 < c) (hb : 0 < B) (hn : 1 < N) (hC : 0 ≤ C)
    (big : 200*B*C + C^2 ≤ ε*B^2)
    (hwl : ∀ e l, 0 ≤ wl e l) (pos : 0 < weightP M c B (Real.log N) w wl H)
    (hs : (edgeCount H.1:ℝ) ≤ 100*c*Real.log N) (hv : stampVariation H.1 ≤ 100*B)
    (hd : (n:ℝ) ≤ 2*c*Real.log N) (hk : edgeCount H.1 + n ≤ k)

include hc hb hn hC big hwl pos hs hv hd hk

/-- First inequality of (eq:relwords), before grouping the allowed
stampings by their underlying supports. No rank-sum estimate is used. -/
theorem extensions (U : Finset (StampedSubgraph G (Fin m)))
    (good : ∀ D ∈ U, Added F w M C H n j D) :
    ∑ D ∈ U, capFactor M w D.sub * edgeWeightProd wl D ≤
      Real.exp (203*(n:ℝ)/c) * N^ε * extensionWeight F
        (weightP M c B (Real.log N) w wl) k H j := by
  let W := weightP (G:=G) M c B (Real.log N) w wl
  let P := Real.exp (203*(n:ℝ)/c + ε*Real.log N)
  let J := fun D => if h : D ∈ U then
    (⟨graft H.1 D,(good D h).connected⟩ : ExteriorStamp G m) else H
  have val (D) (h : D ∈ U) : (J D).1 = graft H.1 D := by simp [J,h]
  let Q := fun X : ExteriorStamp G m =>
    if H.1 ≤ X.1 ∧ edgeCount X.1 ≤ k ∧ stampedRank F X.1 = stampedRank F H.1 + j
    then W X / W H else 0
  have inj : Set.InjOn J ↑U := by
    intro D d E e eq
    have a := good D d
    have b := good E e
    apply Diagonal.unique_extension H.1 D E a.cover b.cover a.fresh b.fresh
    rw [← val D d,← val E e,eq]
  have q0 (Y : ExteriorStamp G m) : 0 ≤ Q Y := by
    unfold Q
    split
    · exact div_nonneg (weightP_nonneg _ _ _ _ _ _ hwl _) pos.le
    · exact le_rfl
  have hsum : ∑ D ∈ U, Q (J D) ≤ extensionWeight F W k H j := by
    rw [← Finset.sum_image inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun Y _ _ => q0 Y)
  have single (D) (h : D ∈ U) : capFactor M w D.sub * edgeWeightProd wl D ≤ P * Q (J D) := by
    have g := good D h
    have ok : H.1 ≤ (J D).1 ∧ edgeCount (J D).1 ≤ k ∧
        stampedRank F (J D).1 = stampedRank F H.1 + j := by
      rw [val D h,g.count]
      exact ⟨graft_left _ _,hk,g.rank⟩
    unfold Q
    rw [ite_eq_left ok,show J D = ⟨graft H.1 D,g.connected⟩ from Subtype.ext (val _ h)]
    exact g.price hc hb hn hC big hwl pos hs hv hd
  refine (Finset.sum_le_sum single).trans ?_
  rw [← Finset.mul_sum,show Real.exp (203*(n:ℝ)/c) * N^ε = P by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hn),← Real.exp_add,mul_comm (Real.log N)]]
  exact mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le

end
end CoulombR12.SupportSums
