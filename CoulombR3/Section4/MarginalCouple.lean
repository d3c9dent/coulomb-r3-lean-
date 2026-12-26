import CoulombR3.Section4.MarginalPathLimit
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


lemma coupling {g : X → Y} {h : X → Z} {F : Y → Z → ℝ}
    {ξ : Measure Z} (u : MeasurePreserving g μ ν) (v : MeasurePreserving h μ ξ)
    (m : Measurable (uncurry F)) (p : ∀ y z, 0 ≤ F y z)
    (i : Integrable (fun x => F (g x) (h x)) μ) :
    infCost F ν ξ ≤ ∫ x, F (g x) (h x) ∂μ := by
  let d (x) := (g x,h x)
  have md : Measurable d := u.measurable.prodMk v.measurable
  have a : Plan ν ξ (μ.map d) := by
    constructor
    · rw [Measure.map_map measurable_fst md]; exact u.map_eq
    rw [Measure.map_map measurable_snd md]; exact v.map_eq
  have j : Integrable (uncurry F) (μ.map d) :=
    (integrable_map_measure m.aestronglyMeasurable md.aemeasurable).2 i
  exact (a.apply p j).trans_eq (integral_map md.aemeasurable m.aestronglyMeasurable)

def actual (kn : k ≤ n) (t : ℝ) (x : State n) := first kn (run x t)
def target (B : ExtendedBackground) (kn : k ≤ n) (t : ℝ) (x : State n) :=
  first kn (reference B t x)

def costAt (B : ExtendedBackground) (kn : k ≤ n) (t : ℝ) (x : State n) :=
  jointSq (actual kn t x) (target B kn t x)

lemma actual_law (B : ExtendedBackground) (np : 0 < (n:ℝ)) (kn : k ≤ n) (ht : 0 ≤ t) :
    MeasurePreserving (actual kn t) (samples B (Fin n)) (trueLaw (law B 0) kn t) :=
  ⟨(first_m kn).comp (run_meas np ht),(Measure.map_map (first_m kn) (run_meas np ht)).symm⟩

lemma ref_law (n : ℕ) (ht : t ∈ Icc 0 B.T) :
    MeasurePreserving (reference B t) (samples B (Fin n)) (copies (law B t) n) := by
  have := prob ht
  exact measurePreserving_pi (fun _ => law B 0) (fun _ => law B t)
    (f:=fun _ => B.Φ t) (fun _ => law_flow ht)

lemma target_law (kn : k ≤ n) (ht : t ∈ Icc 0 B.T) :
    MeasurePreserving (target B kn t) (samples B (Fin n)) (copies (law B t) k) := by
  have := prob ht
  exact (select_preserve (law B t) (Fin.castLEEmb kn).injective).comp (ref_law n ht)

lemma joint_m (k : ℕ) : Measurable (uncurry (jointSq (k:=k))) := by
  unfold jointSq Quadratic.sq uncurry
  fun_prop

def jointDist (B : ExtendedBackground) (kn : k ≤ n) (t : ℝ) :=
  jointW2 (trueLaw (law B 0) kn t) (copies (law B t) k)

theorem joint_bound (np : 0 < (n:ℝ)) (kn : k ≤ n) (ht : t ∈ Icc 0 B.T)
    (i : Integrable (costAt B kn t) (samples B (Fin n))) :
    jointDist B kn t ^ 2 ≤ ∫ x, costAt B kn t x ∂samples B (Fin n) := by
  rw [jointDist,jointW2,Real.sq_sqrt (infCost_nn jointSq_nn _ _)]
  exact coupling (actual_law B np kn ht.1) (target_law kn ht) (joint_m k) jointSq_nn i

end
end CoulombR3.Section4.Marginal
