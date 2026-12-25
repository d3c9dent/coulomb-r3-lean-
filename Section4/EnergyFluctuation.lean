import CoulombR3.Section4.EnergySupremum
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}

open ProbabilityTheory TreeVolume


def fluct (B : ExtendedBackground) (x : State n) (t : ℝ) :=
  mean (refKin B t) x - kinF B t
def worst (B : ExtendedBackground) (x : State n) :=
  bulkSupOn (fun t => |fluct B x t|) B.T
def slope (B : ExtendedBackground) (t : ℝ) (x : State n) :=
  mean (refPower B t) x - ∫ z, refPower B t z ∂law B 0

lemma slope_eq (G : Background.Solution a T) (ht : t ∈ Icc 0 T) (x : State n) :
    slope G.extended t x = mean (refPower G.extended t) x - powerF G.extended t :=
  congrArg (mean (refPower G.extended t) x - ·) (power_expected G ht)

lemma center_m {f : ℝ → X → ℝ} (m : Measurable (uncurry f)) (μ : Measure X)
    [IsFiniteMeasure μ] (n : ℕ) :
    Measurable (uncurry (fun t (x : Fin n → X) => mean (f t) x - ∫ z, f t z ∂μ)) := by
  have h : Measurable (fun u => ∫ z, f u z ∂μ) :=
    m.stronglyMeasurable.integral_prod_right'.measurable
  have g (i : Fin n) : Measurable (fun p : ℝ × (Fin n → X) => f p.1 (p.2 i)) :=
    m.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  unfold uncurry mean
  apply Measurable.sub
  · exact (Finset.measurable_fun_sum Finset.univ fun i _ => g i).div_const _
  exact h.comp measurable_fst

lemma slope_m (G : Background.Solution a T) (n : ℕ) :
    Measurable (uncurry (slope (n:=n) G.extended)) := by
  have := prob (origin G.extended)
  exact center_m (power_m G) (law G.extended 0) n

lemma slope_cont (G : Background.Solution a T) (x : State n) :
    ContinuousOn (fun t => slope G.extended t x) (Icc 0 T) := by
  have c : ContinuousOn (fun t => mean (refPower G.extended t) x) (Icc 0 T) :=
    (continuousOn_finsetSum _ fun i _ => power_cont G (x i)).div_const _
  exact (c.sub (powerF_cont G)).congr fun t ht => slope_eq G ht x

lemma fluct_cont (G : Background.Solution a T) (x : State n) :
    ContinuousOn (fluct G.extended x) (Icc 0 T) := by
  have c (i : Fin n) : Continuous (fun t => ke (G.Φ t (x i))) :=
    continuous_const.mul ((G.curve _).snd.norm.pow 2)
  have v : Continuous (fun t => mean (refKin G.extended t) x) :=
    (continuous_finsetSum _ fun i _ => c i).div_const _
  exact v.continuousOn.sub (kinF_cont G)

lemma worst_m (G : Background.Solution a T) (n : ℕ) :
    Measurable (worst (n:=n) G.extended) := by
  apply sup_meas (F:=fun x t => |fluct G.extended x t|)
  · intro t _
    have c (i : Fin n) : Continuous (fun x : State n => refKin G.extended t (x i)) := by
      have u : Continuous (fun x : State n => x i) := continuous_apply _
      have a := G.joint.comp ((continuous_const (y:=t)).prodMk u)
      exact continuous_const.mul (a.snd.norm.pow 2)
    exact (((continuous_finsetSum _ fun i _ => c i).div_const _).sub continuous_const).abs
  intro x
  exact isCompact_Icc.bddAbove_image (fluct_cont G x).abs

lemma worst_nn (G : Background.Solution a T) (x : State n) : 0 ≤ worst G.extended x :=
  (abs_nonneg _).trans (at_le_sup (fluct_cont G x).abs G.origin)

end
end CoulombR3.Section4.Energy
