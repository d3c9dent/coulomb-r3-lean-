import CoulombR3.Section3.PinsClock

/-! Variation of the actual new stamps before the uniform bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.QuantileDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
variable {T N : ℝ}

open CoulombR3.Section3.Pins
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- Keep the edge count and block count of the actual old stamps until
the last comparison. The path estimate comes from Pins.close_times. -/
theorem variation {B c : ℝ} {M : ℕ} (ht : 0 < T) (hn : 3 ≤ N)
    (hb : 0 < B) (hc : 0 < c) (hc' : c ≤ 1)
    (X : ConnStampedSubgraph G (Fin (blockCount N)))
    (sz : graphSizeD c B (Real.log N) X.1 ≤ 100)
    {E : Sym2 V → Set ℝ} {x t : Sym2 V → ℝ} (oldx : x ∈ box (bins V T hn) E X)
    (limit : ∀ e ∈ X.1.sub.edgeSet, t e ≤ T)
    {D : Finset (Sym2 V)} (big : D.card ≤ M)
    (move : ∀ e ∈ X.1.sub.edgeSet, e ∉ D → |t e-x e| < blockLen T N) :
    let Y := restamp X.1.sub (bins V T hn) t
    stampVariation Y ≤ 100*B+2*(M:ℝ)+2*((edgeCount X.1:ℝ)/blockCount N) ∧
    100*B+2*(M:ℝ)+2*((edgeCount X.1:ℝ)/blockCount N) ≤ variationCap B M ∧
    Accurate X.1.sub T hn t B M := by
  intro Y
  have l := log_pos_of_three_le hn
  have b : (0:ℝ) < blockCount N := Nat.cast_pos.mpr (one_le_blockCount hn)
  have w : (edgeCount X.1:ℝ)/blockCount N ≤ 100 := by
    rw [div_le_iff₀ b]
    apply ((div_le_iff₀ (mul_pos hc l)).mp (max_le_iff.mp sz).1).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (mul_le_of_le_one_left l.le hc').trans (Nat.le_ceil _)
  refine ⟨?_,?_,close_times ht hn hb hc hc' X sz oldx limit big move⟩
  · have g : stampVariation X.1 ≤ 100*B := (div_le_iff₀ hb).mp (max_le_iff.mp sz).2
    apply le_trans (b := stampVariation X.1 + 2*((M:ℝ)+edgeCount X.1/blockCount N))
    swap
    · linarith only [g]
    apply retain_u (X:=X.1) (Y:=Y) rfl big
    intro e he h
    have eq : Y.stamp e = some (wordBin T hn (t e)) := by simp [Y,restamp,he,bins]
    rw [normStamp,normStamp,eq,(stamp_of_box oldx e he).1]
    exact bin_gap ht hn _ _ (move e he h)
  · unfold variationCap
    linarith only [w]

end
end CoulombR12.QuantileDetails
