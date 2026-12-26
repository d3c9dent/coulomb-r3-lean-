import CoulombR3.Section4.MarginalCost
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


def remainder (B : ExtendedBackground) (C c ε : ℝ) (n : ℕ) :=
  ∫ x in (event B C c ε n)ᶜ, initial x ∂samples B (Fin n)

lemma initial_bound (B : ExtendedBackground) (E : Set (State n)) [NeZero n] :
    (∫ x in E, initial x ∂samples B (Fin n)) ≤
      initialCap B 2 ^ ((1:ℝ)/2) * (samples B (Fin n)).real E ^ (1-(1:ℝ)/2) := by
  have a (x : State n) := Real.norm_of_nonneg (zero_le_one.trans (initial_one x))
  have b := initial_moment B (p:=2) (by norm_num) (by norm_num) n
  have m : Integrable (fun x => ‖initial x‖ ^ (2:ℝ)) (samples B (Fin n)) ∧
      (∫ x, ‖initial x‖ ^ (2:ℝ) ∂samples B (Fin n)) ≤ initialCap B 2 := by
    simpa only [a] using b
  have w := restricted_power (initial_m n).aemeasurable (p:=1) one_pos
    (by norm_num : (1:ℝ) < 2) m.1 m.2 E
  simpa only [Real.rpow_one,a] using w

lemma remainder_limit (h : High B (fun _ => Rates.Good B C c ε)) :
    Tendsto (remainder B C c ε) atTop (𝓝 0) := by
  have v := (zero_power (bad_small h) (show (0:ℝ) < 1-1/2 by norm_num)).const_mul
    (initialCap B 2 ^ ((1:ℝ)/2))
  rw [mul_zero] at v
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun x =>
    zero_le_one.trans (initial_one x)) ?_ v
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  let : NeZero n := ⟨np.ne'⟩
  exact initial_bound _ _

def allowance (B : ExtendedBackground) (C c ε : ℝ) (k n : ℕ) :=
  k * (n:ℝ)^(-1+ε) + k * (siteCap B * remainder B C c ε n)

lemma allowance_small (h : High B (fun _ => Rates.Good B C c ε)) (small : ε < 1/12)
    (k : ℕ) : Tendsto (allowance B C c ε k) atTop (𝓝 0) := by
  have a := ((decay_power (show -1+ε < 0 by linarith)).const_mul (k:ℝ)).add
    (((remainder_limit h).const_mul (siteCap B)).const_mul (k:ℝ))
  simp only [mul_zero,add_zero] at a
  exact a

theorem cost_bound (G : Background.Solution a T) (np : 0 < (n:ℝ)) (C c ε : ℝ)
    (kn : k ≤ n) (ht : t ∈ Icc 0 T) :
    jointDist G.extended kn t ^ 2 ≤ allowance G.extended C c ε k n := by
  let : NeZero n := ⟨by exact_mod_cast np.ne'⟩
  have a := good_cost G np C c ε kn ht
  have b := bad_cost G np C c ε kn ht
  have i := a.1.union b.1
  rw [union_compl_self,integrableOn_univ] at i
  apply (joint_bound np kn ht i).trans
  rw [←integral_add_compl (event_m _ C c ε n) i,allowance,←scale_sq np]
  exact add_le_add a.2 b.2

end
end CoulombR3.Section4.Marginal
