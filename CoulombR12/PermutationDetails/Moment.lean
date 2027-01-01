import CoulombR12.PermutationDetails.Variance

/-! Conditional Jensen for every exponent below three, first on the consecutive pairs and then over all uniform permutations. -/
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

open CoulombR3.Section4.Energy (pot_m pot_nn)

lemma prices (B : IntervalBackground) (σ : Shuffles n) (h : 1 ≤ p) (u : p < 3)
    (a : Fin (n/2)) :
    Integrable (fun x => cost (group (schedule σ) x a)^p) (samples B (Fin n)) ∧
    (∫ x, cost (group (schedule σ) x a)^p ∂samples B (Fin n)) ≤ Energy.momentCap B p := by
  let e : Edge n := (schedule σ (a,0),schedule σ (a,1))
  exact Energy.link_moment B e (zero_lt_one.trans_le h) u

theorem shuffle_moment (B : IntervalBackground) (hn : 2 ≤ n) (σ : Shuffles n)
    (h : 1 ≤ p) (u : p < 3) :
    Integrable (fun x => (observed x σ)^p) (samples B (Fin n)) ∧
    (∫ x, (observed x σ)^p ∂samples B (Fin n)) ≤ Energy.momentCap B p := by
  let : NeZero (n/2) := ⟨by omega⟩
  have m : Measurable (fun x => observed x σ) :=
    (mean_m _).comp (law B σ).measurable
  refine jensen (fun a x => cost (group (schedule σ) x a)^p)
    (m.pow_const _) ?_ ?_ (prices B σ h u)
  · intro x
    exact Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg (fun i _ => link_nn pair _))
      (Nat.cast_nonneg _)) _
  intro x
  have j := power h (fun a => cost (group (schedule σ) x a)) (fun _ => link_nn pair _)
  rw [Fintype.card_fin] at j ⊢
  exact j

theorem potential_moment (B : IntervalBackground) (hn : 2 ≤ n)
    (h : 1 ≤ p) (u : p < 3) :
    Integrable (fun x => (2*pot x)^p) (samples B (Fin n)) ∧
    (∫ x, (2*pot x)^p ∂samples B (Fin n)) ≤ Energy.momentCap B p := by
  refine jensen (fun σ x => (observed x σ)^p)
    ((measurable_const.mul (pot_m n)).pow_const _)
    (fun x => Real.rpow_nonneg (mul_nonneg (by norm_num) (pot_nn x)) _)
    ?_ (fun σ => shuffle_moment B hn σ h u)
  intro x
  have a : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have v := pot_nn x
  have b : 2*pot x ≤ avg (observed x) := by
    rw [conditional hn,le_div_iff₀ (by linarith : 0 < (n:ℝ)-1)]
    linarith
  have nn (σ : Shuffles n) : 0 ≤ observed x σ := by
    unfold observed mean cost
    exact div_nonneg (Finset.sum_nonneg fun _ _ => link_nn _ _) (by positivity)
  exact (Real.rpow_le_rpow (by positivity) b (zero_le_one.trans h)).trans
    (power h _ nn)

end
end CoulombR12.PermutationDetails
