import CoulombR3.Section4.MarginalCouple
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Marginal
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Averages Energy TreeVolume
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ σ : Measure PhasePoint} {G : Background.Solution a T} {P : Background.ClassicalDensity T}
    {i j₀ : Fin n} {E F : Set (State n)} {A : Set (State k)} {α β γ θ : ℝ}


def site (B : ExtendedBackground) (t : ℝ) (i : Fin n) (x : State n) :=
  sq (run x t i) (B.Φ t (x i))

lemma site_m (B : ExtendedBackground) (np : 0 < (n:ℝ)) (ht : 0 ≤ t) (i : Fin n) :
    Measurable (site B t i) := by
  have c : Measurable (fun x : State n => run x t i) := (measurable_pi_apply i).comp (run_meas np ht)
  have d : Measurable (fun x : State n => B.Φ t (x i)) :=
    (B.hΦ_meas t).comp (measurable_pi_apply i)
  exact ((c.fst.sub d.fst).norm.pow_const 2).add ((c.snd.sub d.snd).norm.pow_const 2)

lemma site_cov (B : ExtendedBackground) (np : 0 < (n:ℝ)) (ht : 0 ≤ t) :
    Covariant (site (n:=n) B t) := by
  intro e x h i
  rw [site,relabel_run e np h ht]
  rfl

lemma cost_le_score (np : 0 < (n:ℝ)) (kn : k ≤ n) (ht : t ∈ Icc 0 B.T)
    (h : x ∈ event B C c ε n) :
    costAt B kn t x ≤ selected B (Fin.castLE kn) x := by
  unfold costAt jointSq selected
  apply Finset.sum_le_sum
  intro i _
  let j := Fin.castLE kn i
  change sq (run x t j) (B.Φ t (x j)) ≤ Rates.error B x j ^ 2
  have b := event_label np h j ht
  apply le_trans _ (pow_le_pow_left₀ (show 0 ≤ labelDist B x j t by unfold labelDist;positivity) b 2)
  unfold Quadratic.sq labelDist
  nlinarith [mul_nonneg (norm_nonneg ((run x t j).1-(B.Φ t (x j)).1))
    (norm_nonneg ((run x t j).2-(B.Φ t (x j)).2))]

lemma site_bound (G : Background.Solution a T) (ht : t ∈ Icc 0 T)
    (h : inside G.extended x) (i : Fin n) :
    site G.extended t i x ≤ 2 * sq (run x t i) 0 + 4*G.extended.C0^2 := by
  have v : ‖G.extended.Φ t (x i)‖ ≤ G.extended.C0 := by
    rw [Prod.norm_def]
    exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))).trans (h.flow ht i)
  have d := sq_ball (show ‖(0:PhasePoint)‖ ≤ 0 by simp) v
  unfold site
  linarith [sq_add (run x t i) 0 (G.extended.Φ t (x i))]

def siteCap (B : ExtendedBackground) := 12 + 8*B.C0^2

lemma site_mean (G : Background.Solution a T) (np : 0 < (n:ℝ)) (ht : t ∈ Icc 0 T)
    (h : x ∈ region G.extended n) :
    (∑ i, site G.extended t i x) / n ≤ siteCap G.extended * initial x := by
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum
    (fun i _ => site_bound G ht h.2 i)) np.le).trans
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,add_div]
  rw [mul_div_assoc,mul_div_assoc (4:ℝ),mul_div_cancel_left₀ _ np.ne']
  have a := phase_cap (B:=G.extended) np h.1 ht h.2.base
  unfold phaseMoment Matching.mean at a
  unfold siteCap
  linarith [mul_le_mul_of_nonneg_left (initial_one x) (sq_nonneg G.extended.C0)]

end
end CoulombR3.Section4.Marginal
