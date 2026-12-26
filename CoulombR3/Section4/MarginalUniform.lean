import CoulombR3.Section4.MarginalTestBound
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


def trueLaw (ρ : Measure PhasePoint) (kn : k ≤ n) (t : ℝ) :=
  marginal kn (evolve (copies ρ n) t)

def distance (B : ExtendedBackground) (kn : k ≤ n) (t : ℝ) :=
  tv (trueLaw (law B 0) kn t) (copies (law B t) k)

lemma prob_true (ρ : Measure PhasePoint) [IsProbabilityMeasure ρ] (np : 0 < (n:ℝ))
    (kn : k ≤ n) (ht : 0 ≤ t) :
    IsProbabilityMeasure (trueLaw ρ kn t) := by
  have h := evolve_prob (M:=copies ρ n) np ht
  exact marginal_prob kn

lemma distance_one (np : 0 < (n:ℝ)) (kn : k ≤ n) (ht : t ∈ Icc 0 B.T) :
    distance B kn t ≤ 1 := by
  have := prob (origin B)
  have := prob ht
  have := prob_true (law B 0) np kn ht.1
  exact tv_one _ _

def constant (P : Background.ClassicalDensity T) (R : ℝ) :=
  Real.sqrt (8*price P R) + (1+size R)

lemma constant_pos (P : Background.ClassicalDensity T) (R : ℝ) :
    0 < constant P R := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
      (add_pos_of_pos_of_nonneg one_pos (size_nn R))

lemma one_time (G : Background.Solution a T) (P : Background.ClassicalDensity T)
    (ht : t ∈ Icc 0 T) (f : P.f t = G.extended.f t)
    (kp : 0 < k) (kn : k ≤ n) (ep : 0 < ε) (u : C ≤ R)
    (b : 1/2 ≤ (samples G.extended (Fin n)).real (event G.extended C c ε n)) :
    distance G.extended kn t ≤
      (samples G.extended (Fin n)).real (event G.extended C c ε n)ᶜ +
        constant P R * Real.sqrt (k*scale n ε) := by
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast kp.trans_le kn
  have r := zero_lt_one.trans_le np
  let B := G.extended
  have u₀ := scale_pos r ε
  have v := event_m B C c ε n
  have h := half_pos_measure b
  have := prob (B:=B) ht
  have := reference_prob (B:=B) ht R u₀.le
  have := evolve_prob (M:=samples B (Fin n)) r ht.1
  have := conditioned_prob r ht.1 h
  exact joined (M:=evolve (samples B (Fin n)) t) (exchange_event r ht.1) kp kn u₀.le
    (price_pos P R).le (likelihood G P ht f np ep u b)
    ((map_tv (run_meas r ht.1)).trans (cond_tv v h)) (regular_tv ht R u₀.le k) (size_nn R)

end
end CoulombR3.Section4.Marginal
