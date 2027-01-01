import CoulombR12.AdjacentDetails.Product

/-! Choose either two large gaps or one large and one dyadically restricted gap. These are actual Hilbert–Schmidt costs on the same time set. -/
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

theorem compare_bin (a : Ready c K Z p q J D C G) (v : Limit c q J x D C Y)
    (ij : j ≠ i) (ki : k ≠ i) (kj : k ≠ j) (dp : 0 < d)
    (lo : ∀ t ∈ G, D ≤ Lag.gap c t i) (hi : ∀ t ∈ G, D ≤ Lag.gap c t j)
    (ll : ∀ t ∈ G, d*D ≤ Lag.gap c t k) (hh : ∀ t ∈ G, Lag.gap c t k ≤ C*(d*D))
    (bp : 0 ≤ b) (e : ratio c x i j = b^2) :
    CycleSum.bill c K Z p q G ≤ ENNReal.ofReal
      (Y * (d * b * min 1 ((speed c x i / (d * speed c x k))^(3/2:ℝ)))) := by
  have yn := v.pos
  have cp : 0 < C := by linarith [a.cp]
  have pi := a.pos i
  have pj := a.pos j
  have u (l : V) : 0 < speed c x l := mul_pos (v.speeds.pos _) (v.speeds.pos _)
  rcases min_choice (1:ℝ) ((speed c x i / (d * speed c x k))^(3/2:ℝ)) with w|w
  · rw [w,mul_one]
    refine CycleSum.square a ij (a.large ki dp lo hh) (a.large kj dp hi hh)
      (by positivity) (by positivity) ?_
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (v.rate i j ij)
      (sq_nonneg d)).trans_eq ?_)
    · unfold CycleSum.rate;ring
    rw [e]
    ring
  rw [w]
  have p := u i
  have z := u k
  refine CycleSum.square a kj (a.large kj dp hi hh) (a.free k dp ll hh)
    (by positivity) (by positivity) ?_
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right (v.rate j k kj) dp.le).trans_eq ?_)
  · unfold CycleSum.rate
    field_simp
  rw [swap_ratio v.speeds c i j k,e,mul_pow Y,mul_pow (d*b),raised (by positivity)]
  field_simp

end
end CoulombR12.AdjacentDetails
