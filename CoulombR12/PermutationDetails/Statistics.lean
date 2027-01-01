import CoulombR12.PermutationDetails.Blocks

/-! Before conditioning, the successive pair costs have product law. Their average has the variance of one cost divided by the exact number of pairs. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PermutationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles CoulombR3.Section3
open CoulombR3.Section4.Energy (pe pot link Edge same diag link_m link_nn)
open CoulombR3.Section4.Matching (mean)
open CoulombR3.Section4.Averages (copies mean_second mean_l2 mean_integral)
open CoulombR3.Section4.Marginal (group block Partition group_preserve)
open ProbabilityTheory
variable {n m : ℕ} {x : State n} {i j l k : Fin n} {B : IntervalBackground} {p C : ℝ}
set_option linter.unusedSectionVars false

open CoulombR3.Section4.Energy (moved)

lemma law_mean (B : IntervalBackground) :
    (∫ z, cost z ∂samples B (Fin 2)) = 2*Energy.potF B 0 := by
  simpa [cost,pair,same] using Energy.link_mean B pair

lemma mean_m (m : ℕ) : Measurable (fun x : Fin m → State 2 => mean cost x) := by
  have d : Measurable cost := link_m _
  unfold mean
  fun_prop

lemma mean_mem (B : IntervalBackground) (m : ℕ) :
    MemLp (mean cost) 2 (copies (samples B (Fin 2)) m) :=
  mean_l2 (Energy.link_l2 B pair).1 m

theorem statistics (B : IntervalBackground) (hn : 2 ≤ n) (σ : Shuffles n) :
    (∫ x, observed x σ ∂samples B (Fin n)) = 2*Energy.potF B 0 ∧
    MemLp (fun x => observed x σ) 2 (samples B (Fin n)) ∧
    (∫ x, (observed x σ-2*Energy.potF B 0)^2 ∂samples B (Fin n)) =
      variance cost (samples B (Fin 2)) / ((n/2:ℕ):ℝ) := by
  let : NeZero (n/2) := ⟨by omega⟩
  have m : MemLp cost 2 (samples B (Fin 2)) := (Energy.link_l2 B pair).1
  have h := law B σ
  unfold observed
  refine ⟨?_,(mean_mem B _).comp_measurePreserving h,?_⟩
  · rw [moved h (mean_m _),mean_integral (m.integrable (by norm_num)),law_mean]
  have g : Measurable (fun x : Fin (n/2) → State 2 =>
      (mean cost x - 2*Energy.potF B 0)^2) :=
    ((mean_m _).sub measurable_const).pow_const _
  rw [moved h g,←law_mean]
  exact mean_second m

theorem law_moment (B : IntervalBackground) (h : 1 ≤ p) (u : p < 3) :
    Integrable (fun z => cost z ^ p) (samples B (Fin 2)) ∧
    (∫ z, cost z ^ p ∂samples B (Fin 2)) ≤ Energy.momentCap B p :=
  Energy.link_moment B pair (zero_lt_one.trans_le h) u

end
end CoulombR12.PermutationDetails
