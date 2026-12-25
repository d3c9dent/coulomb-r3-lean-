import CoulombR3.Section4.MarginalTaylor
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


def slopeBound (P : Background.ClassicalDensity T) := Real.sqrt (P.cf/2)

lemma slope_sq (P : Background.ClassicalDensity T) : slopeBound P ^ 2 = P.cf/2 :=
  Real.sq_sqrt (half_pos P.hcf).le

lemma slope_pos (P : Background.ClassicalDensity T) : 0 < slopeBound P :=
  Real.sqrt_pos.2 (half_pos P.hcf)

variable (P : Background.ClassicalDensity T) (ht : t ∈ Icc 0 T)
include ht

lemma directional (z h : PhasePoint) :
    (P.phaseD t z h)^2 ≤ 2*P.cf*P.f t z*‖h‖^2 := by
  by_cases h0 : h = 0
  · simp [h0]
  have a : 0 < ‖h‖ := norm_pos_iff.mpr h0
  have c := P.hcf
  let v := -(P.phaseD t z h)/(P.cf*‖h‖^2)
  have u := (P.nonneg t ht _).trans (taylor P ht z (v•h))
  rw [map_smul,smul_eq_mul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at u
  unfold v at u
  field_simp at u
  linarith

lemma derivative_bound (z : PhasePoint) :
    ‖P.phaseD t z‖ ≤ 2*slopeBound P*Real.sqrt (P.f t z) := by
  have s := slope_pos P
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,mul_pow,slope_sq,Real.sq_sqrt (P.nonneg _ ht _)]
  exact (directional P ht z h).trans_eq (by ring)

lemma gradient_sq (z : PhasePoint) : ‖P.phaseD t z‖^2 ≤ 2*P.cf*P.f t z := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (derivative_bound P ht z) 2).trans_eq
  rw [mul_pow,mul_pow,slope_sq,Real.sq_sqrt (P.nonneg _ ht _)]
  ring

lemma root_square (z w : PhasePoint) :
    P.f t w ≤ (Real.sqrt (P.f t z) + slopeBound P*‖w-z‖)^2 := by
  have d := ((P.phaseD t z).le_opNorm (w-z)).trans
    (mul_le_mul_of_nonneg_right (derivative_bound P ht z) (norm_nonneg _))
  rw [Real.norm_eq_abs] at d
  have a := taylor P ht z (w-z)
  rw [add_sub_cancel] at a
  rw [add_sq,Real.sq_sqrt (P.nonneg _ ht _),mul_pow,slope_sq]
  linarith [(abs_le.mp d).2]

lemma root_lip (z w : PhasePoint) :
    |Real.sqrt (P.f t w)-Real.sqrt (P.f t z)| ≤ slopeBound P * ‖w-z‖ := by
  have s := slope_pos P
  have b (z w) := Real.sqrt_le_iff.mpr
    (And.intro (by positivity) (root_square P ht z w))
  rw [abs_sub_le_iff]
  exact ⟨by linarith [b z w],by have e := b w z;rw [norm_sub_rev] at e;linarith⟩

end
end CoulombR3.Section4.Marginal
