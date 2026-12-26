import CoulombR3.Section4.MarginalRemainder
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


def JointConvergence (B : ExtendedBackground) (k : ℕ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ kn : k ≤ n, ∀ t ∈ Icc 0 B.T,
    jointDist B kn t < δ

lemma joint_limit (G : Background.Solution a T) (k : ℕ) (small : ε < 1/12)
    (h : High G.extended (fun _ => Rates.Good G.extended C c ε)) :
    JointConvergence G.extended k := by
  intro δ dp
  have a := (allowance_small h small k).eventually (gt_mem_nhds (pow_pos dp 2))
  filter_upwards [a,eventually_gt_atTop (0:ℕ)] with n b np kn t ht
  have v := (cost_bound G (n:=n) (by exact_mod_cast np) C c ε kn ht).trans_lt b
  exact lt_of_not_ge fun z => v.not_ge (pow_le_pow_left₀ dp.le z 2)

def Fixed (B : ExtendedBackground) (k : ℕ) :=
  PathConvergence B k ∧ JointConvergence B k ∧
  ∀ {n : ℕ} (kn : k ≤ n),
    MeasurePreserving (independent B kn) (samples B (Fin n)) (copies (pathLaw B) k)

def Conclusion (B : ExtendedBackground) (ε : ℝ) :=
  (∃ C d : ℝ, 0 < C ∧ 0 < d ∧ TVRate B ε C d) ∧ ∀ k : ℕ, Fixed B k

theorem from_rates (G : Background.Solution a T) (P : Background.ClassicalDensity T)
    (fit : P.f = G.f) (ep : 0 < ε) (small : ε < 1/12)
    (h : High G.extended (fun _ => Rates.Good G.extended C c ε)) :
    Conclusion G.extended ε :=
  ⟨tv_rate G P fit ep h,fun k => ⟨path_limit G k small h,joint_limit G k small h,
    fun kn => independent_law G.extended kn⟩⟩

/-- Proposition (p:tv) under the manuscript field budget, with the original
unconditioned product sample and the unmodified particle dynamics. -/
theorem proposition_4_3_tv (P : Background.ClassicalDensity T)
    (ha : 0 < a) (hat : a ≤ T) (ht : T ≤ 1)
    (budget : ∫ t in Icc 0 T, (t+a)*P.D₀ t ≤ 1/16)
    (ep : 0 < ε) (small : ε < 1/12) :
    Conclusion (P.positive ha hat ht budget).extended ε := by
  let G := (P.positive ha hat ht budget).solution
  obtain ⟨C,c,_,_,h⟩ := Rates.proposition_4_1_rates G ep
  exact from_rates G P rfl ep small h

end
end CoulombR3.Section4.Marginal
