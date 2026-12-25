import CoulombR3.Section4.EnergyJensen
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
variable [NeZero n]

def initialCap (B : ExtendedBackground) (p : ℝ) :=
  (1/2:ℝ)*((2+B.C0^2)^p + momentCap B p)

lemma kin_c (n : ℕ) : Continuous (kin (n:=n)) := by unfold kin mean ke;fun_prop
lemma pot_m (n : ℕ) : Measurable (pot (n:=n)) := by unfold pot pe;fun_prop
lemma initial_m (n : ℕ) : Measurable (initial (n:=n)) :=
  measurable_const.add ((kin_c n).measurable.add (pot_m n))

theorem initial_moment (B : ExtendedBackground) (p1 : 1 ≤ p) (p3 : p < 3) (n : ℕ) [NeZero n] :
    Integrable (fun x => initial x ^ p) (samples B (Fin n)) ∧
    (∫ x, initial x ^ p ∂samples B (Fin n)) ≤ initialCap B p := by
  obtain ⟨i,b⟩ := edge_mean B p1 p3 n
  let v := (2+B.C0^2)^p
  have j := ((integrable_const v).add i).const_mul (1/2:ℝ)
  have h := (inside_ae B n).mono fun _ h => initial_major p1 h
  have g : Integrable (fun x => initial x ^ p) (samples B (Fin n)) :=
    j.mono' ((initial_m n).pow_const p).aestronglyMeasurable
      (h.mono fun x hx => (Real.norm_of_nonneg (Real.rpow_nonneg
        (zero_le_one.trans (initial_one x)) p)).le.trans hx)
  refine ⟨g,(integral_mono_ae g j h).trans ?_⟩
  simp only [integral_const_mul,Pi.add_apply,integral_add (integrable_const _) i,
    integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl b) (by norm_num)

end
end CoulombR3.Section4.Energy
