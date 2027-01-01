import CoulombR12.AdjacentDetails.Minimum

/-! Directly sum the bounds on the actual dyadic time pieces. Both choices of the larger neighbour give the same numerical constant 8. -/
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

theorem dyadic (a : Ready c K Z p q J D C G) (v : Limit c q J x D C Y)
    (ij : j ≠ i) (ki : k ≠ i) (kj : k ≠ j)
    (ol : o ≠ l) (ow : o ≠ w) (lw : l ≠ w)
    (sl : speed c x i = x l * x o) (sw : speed c x j = x w * x o)
    (lo : ∀ t ∈ G, D ≤ Lag.gap c t i) (hi : ∀ t ∈ G, D ≤ Lag.gap c t j)
    (E : ℕ → Set (V → ℝ)) (me : ∀ n, MeasurableSet (E n)) (sub : ∀ n, E n ⊆ G)
    (ll : ∀ n, ∀ t ∈ E n, Adjacent.bin 1 n*D ≤ Lag.gap c t k)
    (hh : ∀ n, ∀ t ∈ E n, Lag.gap c t k ≤ C*(Adjacent.bin 1 n*D)) :
    CycleSum.bill c K Z p q (⋃ n, E n) ≤ ENNReal.ofReal
      (Y * (8 * Real.sqrt (x l*x w)*rest x o l w *
        min (1/x o) (min (x l) (x w)/(x k*x (c.after k))))) := by
  have rp : 0 ≤ rest x o l w := Finset.prod_nonneg fun _ _ => sq_nonneg _
  obtain ⟨s,b⟩ := Adjacent.adj (v.speeds.pos o) (v.speeds.pos l) (v.speeds.pos w)
    (v.speeds.pos k) (v.speeds.pos (c.after k)) rp
  have z := v.pos
  have b₀ (n : ℕ) : 0 ≤ Y * Adjacent.term (x o) (x l) (x w) (x k) (x (c.after k))
      (rest x o l w) n := by
    have h := v.speeds.pos o
    have e := v.speeds.pos l
    have f := v.speeds.pos w
    have g := v.speeds.pos k
    have j₀ := v.speeds.pos (c.after k)
    have d := Adjacent.bin_pos zero_lt_one n
    unfold Adjacent.term
    positivity
  unfold CycleSum.bill score
  refine (lintegral_iUnion_le _ _).trans ((tsum_le_tsum (fun n =>
    minimum (a.sub (me n) (sub n)) v ij ki kj n ol ow lw sl sw
      (fun _ h => lo _ (sub n h)) (fun _ h => hi _ (sub n h)) (ll n) (hh n))).trans ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg b₀ (s.mul_left Y),tsum_mul_left]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left b z.le)

end
end CoulombR12.AdjacentDetails
