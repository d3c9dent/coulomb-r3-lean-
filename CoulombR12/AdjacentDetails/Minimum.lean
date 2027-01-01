import CoulombR12.AdjacentDetails.Bin

/-! The pointwise minimum on each dyadic bin in the exact speeds of the two neighbours and both speeds of the third gap. This includes the triangle case. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AdjacentDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Lag
open CycleBox CycleTime CycleSpeed
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j k o l w : V}
    {D C d Y u r s h b P : ℝ} {K : Set PhasePoint} {Z : V → Motion}
    {p q J x : V → ℝ} {G : Set (V → ℝ)}

theorem minimum (a : Ready c K Z p q J D C G) (v : Limit c q J x D C Y)
    (ij : j ≠ i) (ki : k ≠ i) (kj : k ≠ j) (n : ℕ)
    (ol : o ≠ l) (ow : o ≠ w) (lw : l ≠ w)
    (sl : speed c x i = x l * x o) (sw : speed c x j = x w * x o)
    (lo : ∀ t ∈ G, D ≤ Lag.gap c t i) (hi : ∀ t ∈ G, D ≤ Lag.gap c t j)
    (ll : ∀ t ∈ G, Adjacent.bin 1 n*D ≤ Lag.gap c t k)
    (hh : ∀ t ∈ G, Lag.gap c t k ≤ C*(Adjacent.bin 1 n*D)) :
    CycleSum.bill c K Z p q G ≤ ENNReal.ofReal
      (Y * Adjacent.term (x o) (x l) (x w) (x k) (x (c.after k)) (rest x o l w) n) := by
  have dp := Adjacent.bin_pos zero_lt_one n
  have rp : 0 ≤ rest x o l w := Finset.prod_nonneg fun _ _ => sq_nonneg _
  have op := v.speeds.pos o
  have e := main_ratio v.speeds ol ow lw sl sw
  have bp : 0 ≤ Real.sqrt (x l*x w)*rest x o l w/x o := by positivity
  have d : Adjacent.bin 1 n*x k*x (c.after k) = Adjacent.bin 1 n * speed c x k :=
    mul_assoc ..
  unfold Adjacent.term
  dsimp only
  rcases le_total (x l) (x w) with h|h
  · rw [min_eq_left h,d,mul_comm (x o) (x l),←sl]
    exact compare_bin a v ij ki kj dp lo hi ll hh bp e
  rw [min_eq_right h,d,mul_comm (x o) (x w),←sw]
  apply compare_bin a v ij.symm kj ki dp hi lo ll hh bp
  rw [←e,ratio,ratio,mul_comm (speed c x j)]

end
end CoulombR12.AdjacentDetails
