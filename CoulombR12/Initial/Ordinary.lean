import CoulombR12.Initial.Series
import CoulombR12.Initial.Gap

/-! Cost of the initial ordinary-gap restriction after the pair union.
The exponent is the one obtained by summing the geometric shell costs. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}
open Passages.Marks
variable {E : Set Pair} {U : Set PhasePoint}


theorem conditional_gap (B : IntervalBackground) (n : 0 < N) (ψ : ℝ) (x : PhasePoint) :
    (law B).real (Prod.mk x ⁻¹' exc N ψ) ≤ (512/7*toll B) / (N^3 * cutoff N ψ^3) := by
  have p : 0 < cutoff N ψ := Real.rpow_pos_of_pos n _
  exact (geometric_cost (covers n ψ x) (per_shell B n p x)).trans_eq (by ring)

theorem gap_algebra (n : 0 < N) (ψ C : ℝ) :
    N^2 * (C / (N^3 * cutoff N ψ^3)) = C * N^(-(30*ψ)) := by
  unfold cutoff
  rw [← Real.rpow_mul_natCast n.le]
  have e : (-(1/3:ℝ)+10*ψ)*(↑(3:ℕ):ℝ) = 30*ψ-1 := by push_cast; ring
  rw [e,Real.rpow_sub_one n.ne',Real.rpow_neg n.le]
  field_simp

theorem valid_law (B : IntervalBackground) (pp : 0 < ψ) :
    High B (fun n y => ∀ i j, i ≠ j → valid (n:ℝ) ψ (y i) (y j)) := by
  have k : 0 ≤ 512/7*toll B := mul_nonneg (by norm_num) (toll_nonneg B)
  apply High.realBound (Decay.power k (show 0 < 30*ψ by positivity))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have p : 0 < cutoff n ψ := Real.rpow_pos_of_pos np _
  have l := conditioned B (exc_meas n ψ) (conditional_gap B np ψ)
  let E (i j : Fin n) := {y : State n | (y i,y j) ∈ exc n ψ}
  have t := union_cost B (bad:=E) (div_nonneg k (by positivity : 0 ≤ (n:ℝ)^3 * cutoff n ψ^3))
    (fun _ _ ij => (pair_cost B ij (exc_meas n ψ)).le.trans l)
  simp only [not_forall,exists_prop]
  exact t.trans_eq (gap_algebra np ψ _)

end
end CoulombR12.Initial
