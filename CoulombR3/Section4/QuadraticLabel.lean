import CoulombR3.Section4.AveragesChebyshev
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Quadratic
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    {f : X → Y → ℝ} {ρ : Measure PhasePoint}


def labelDist (B : ExtendedBackground) (x : State n) (i : Fin n) (t : ℝ) :=
  ‖(run x t i).1 - (B.Φ t (x i)).1‖ + ‖(run x t i).2 - (B.Φ t (x i)).2‖

def labelSup (B : ExtendedBackground) (x : State n) (i : Fin n) :=
  bulkSupOn (fun t => labelDist B x i t ^ 2) B.T

lemma label_le (h : Rates.Good B C c ε x) (i : Fin n) (ht : t ∈ Icc 0 B.T) :
    labelDist B x i t ≤ Rates.error B x i :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (h.sup i t ht)

lemma label_sq (h : Rates.Good B C c ε x) (i : Fin n) (ht : t ∈ Icc 0 B.T) :
    labelDist B x i t ^ 2 ≤ Rates.error B x i ^ 2 :=
  pow_le_pow_left₀ (by unfold labelDist;positivity) (label_le h i ht) _

lemma phase_sq (h : Rates.Good B C c ε x) (i : Fin n) (ht : t ∈ Icc 0 B.T) :
    sq (run x t i) (B.Φ t (x i)) ≤ Rates.error B x i ^ 2 := by
  refine le_trans ?_ (label_sq h i ht)
  unfold sq labelDist
  rw [add_sq,add_right_comm]
  exact le_add_of_nonneg_right (by positivity)

lemma label_mean (h : Rates.Good B C c ε x) :
    (∑ i, labelSup B x i) / n ≤ (n:ℝ)^(-1+ε) := by
  refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_)
    (by positivity)) h.strong
  apply csSup_le ((nonempty_Icc.mpr B.hT.le).image _)
  rintro _ ⟨t,ht,rfl⟩
  exact label_sq h i ht

lemma lifted (S : Background.Solution a T)
    (h : Rates.Good S.extended C c ε x)
    (ht : t ∈ Icc 0 T) [NeZero n] :
    w2 (empirical (run x t)) (phaseDensity (S.extended.f t))^2 ≤
      2*(n:ℝ)^(-1+ε)+4*factor S.extended^2*Averages.initialD S.extended x := by
  apply (lift_assign (B:=S.extended) ht (factor_pos _) (flow_lip S ht) (run x t) x).trans
  unfold Averages.initialD
  rw [empirical_eq (inj_safe h.init)]
  apply add_le_add_left
  rw [←Finset.mul_sum,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact le_trans (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => phase_sq h i ht) (by positivity)) h.strong

end
end CoulombR3.Section4.Quadratic
