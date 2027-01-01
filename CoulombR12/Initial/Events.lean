import CoulombR12.Initial.Ordinary

/-! Initial restrictions can be intersected under the unconditioned
product law. The particle orbit starts from that very sample. -/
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


theorem regular_high (B : IntervalBackground) : High B (fun _ => regular B) := by
  apply (Decay.unit (show (0:ℝ) < 1 by norm_num)).mono
  exact Eventually.of_forall fun n => (ae_iff.mp (regular_ae B n)).le.trans bot_le

theorem regular.orbit (h : regular B y) (k : 0 < n) :
    ∃ P : GroupSystem n, Strong.IsOrbit B y B.T P :=
  physical_exists (trial B n) y k (fun _ _ d => h.2.ne d) ⟨B.hT.le,le_rfl⟩

def tested (B : IntervalBackground) (β γ c : ℝ) (y : State n) :=
  probeGood (trial B n) (bulkKStar β) c (dyadicScaleCount n γ) (dyadicScaleList n γ) y

theorem together (r : Coordinates.Range) (h : High B (fun _ => tested B r.β r.γ r.c))
    (pp : 0 < ψ) :
    High B (fun n y => Passages.Graph.Start B.toVlasovBackground r r.c ψ (trial B n) y ∧
      regular B y ∧ separated y ∧ ∃ P, Strong.IsOrbit B y B.T P) := by
  refine (((regular_high B).both ((separation B).both ((valid_law B pp).both h))).mono ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn y g
  exact ⟨⟨g.1.1,g.2.1.basic (by exact_mod_cast hn),g.2.2.2,g.2.2.1⟩,g.1,g.2.1,g.1.orbit hn⟩

open Returns
variable {W : Weights}

theorem mass (S : Threshold W (law B)) : High B (fun n y => y ∉ S.bad n) := by
  apply High.realBound (Decay.unit (show (0:ℝ) < 19 by norm_num))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [not_not,ofPred_mem_eq]
  exact S.bad_probability hn

end
end CoulombR12.Initial
