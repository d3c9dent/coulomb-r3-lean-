import CoulombR3.Section4.MarginalTestSum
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

open ProbabilityTheory
variable {M N : Measure (State n)} {H : Set X}

lemma test_sqrt (kp : 0 < k) (kn : k ≤ n) (ep : 0 ≤ η) (cp : 0 ≤ C)
    (h : (↑(n/k:ℕ):ℝ) * a^2 / 4 ≤ C*(n*η)) :
    |a| ≤ Real.sqrt (8*C)*Real.sqrt (k*η) := by
  have q : 0 < (↑(n/k:ℕ):ℝ) := by exact_mod_cast Nat.div_pos kn kp
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_left _ q
  have v := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (block_count kp kn) ep) cp
  linarith

theorem exchange_tv [IsProbabilityMeasure ρ] [IsProbabilityMeasure M]
    (s : Exchangeable M) (kp : 0 < k) (kn : k ≤ n) (ep : 0 ≤ η) (cp : 0 ≤ C)
    (d : M ≤ ENNReal.ofReal (Real.exp (C*(n*η))) • copies ρ n) :
    tv (marginal kn M) (copies ρ k) ≤ Real.sqrt (8*C)*Real.sqrt (k*η) :=
  tv_le fun _ h => test_sqrt kp kn ep cp (product_test s kn (partition n k) h d)

lemma min_sqrt (bp : 0 ≤ b) (dp : 0 ≤ d) :
    min 1 (b*d) ≤ (1+d)*Real.sqrt b := by
  rcases le_total b 1 with h|h
  · apply (min_le_right ..).trans
    have l : b ≤ Real.sqrt b := le_of_sq_le_sq
      (by rw [Real.sq_sqrt bp];nlinarith) (Real.sqrt_nonneg _)
    nlinarith
  apply (min_le_left ..).trans
  have u : 1 ≤ Real.sqrt b := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt bp,one_pow]
    exact h
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right dp) u

lemma joined [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    [IsProbabilityMeasure M] [IsProbabilityMeasure N]
    (s : Exchangeable N) (kp : 0 < k) (kn : k ≤ n) (ep : 0 ≤ η) (cp : 0 ≤ C)
    (d : N ≤ ENNReal.ofReal (Real.exp (C*(n*η))) • copies ρ n)
    (l : tv M N ≤ b) (v : tv (copies ρ k) (copies σ k) ≤ min 1 (k*η*D)) (dp : 0 ≤ D) :
    tv (marginal kn M) (copies σ k) ≤ b +
      (Real.sqrt (8*C) + (1+D))*Real.sqrt (k*η) := by
  have := marginal_prob (M:=M) kn
  have := marginal_prob (M:=N) kn
  rw [add_mul]
  exact (tv_triangle _ (marginal kn N) _).trans (add_le_add
    ((map_tv (first_m kn)).trans l) ((tv_triangle _ (copies ρ k) _).trans (add_le_add
      (exchange_tv s kp kn ep cp d) (v.trans (min_sqrt (by positivity) dp)))))

end
end CoulombR3.Section4.Marginal
