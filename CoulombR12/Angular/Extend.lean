import CoulombR12.Radial.Bound

/-! Iteration of the uniform C¹,¹ restart theorem under a priori bounds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Angular
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
open Isometries (Invariant)
open Radial (coeff mass nonneg unit profile)
variable {I : Initial} {X V : ℝ → R3} {f g : ℝ → ℝ}
set_option synthInstance.maxSize 8192

open C11 (Datum)

def radius (D : Datum) := D.solution.c₀
lemma radius_pos (D : Datum) : 0 < radius D := zero_lt_one.trans_le D.solution.hc₀
lemma initial (D : Datum) (e : D.p z ≠ 0) : ‖z‖ ≤ radius D :=
  D.solution.jet.supp 0 (left_mem_Icc.mpr D.positive.le) z (by rwa [D.solution_initial])

/-- Uniform a priori bounds on each existing prefix give a solution on the target interval. -/
theorem extend (D : Datum) (S R C : ℝ) (n : 0 ≤ C)
    (g : ∀ {T : ℝ} (P : Density T), 0 ≤ T → T ≤ S → P.f 0 = D.p →
      (∀ z, P.f T z ≠ 0 → ‖z‖ ≤ R) ∧ ∀ t ∈ Icc 0 T, P.D₀ t ≤ C) :
    ∃ P : Density S, P.f 0 = D.p := by
  obtain ⟨δ,dp,step⟩ := C11.uniform_classical_restart D.compact D.regular R (S*C) S
  have iter (j : ℕ) : ∃ t : ℝ, 0 < t ∧ (S ≤ t ∨ j*δ ≤ t) ∧ ∃ P : Density t, P.f 0 = D.p := by
    induction j with
    | zero =>
      exact ⟨D.time,D.positive,Or.inr (by simpa using D.positive.le),D.solution,D.solution_initial⟩
    | succ j ih =>
      obtain ⟨t,tp,h,P,e⟩ := ih
      by_cases a : S ≤ t
      · exact ⟨t,tp,Or.inl a,P,e⟩
      have le := (lt_of_not_ge a).le
      obtain ⟨u,b⟩ := g P tp.le le e
      have q : (∫ s in (0:ℝ)..t, P.D₀ s) ≤ S*C := by
        rw [intervalIntegral.integral_of_le tp.le]
        refine (setIntegral_mono_on ((Window.gradient_integrable P tp.le).mono_set Ioc_subset_Icc_self)
          (integrableOn_const (C:=C) measure_Ioc_lt_top.ne) measurableSet_Ioc
          (fun r hr => b r (Ioc_subset_Icc_self hr))).trans ?_
        rw [setIntegral_const,Real.volume_real_Ioc_of_le tp.le,sub_zero,smul_eq_mul]
        exact mul_le_mul_of_nonneg_right le n
      obtain ⟨Q,f⟩ := step P tp.le le e u q
      refine ⟨t+δ,add_pos tp dp,Or.inr ?_,Q,(f _ ⟨le_rfl,tp.le⟩).trans e⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      exact add_le_add_left (h.resolve_left a) _
  obtain ⟨j,hj⟩ := exists_nat_gt (S/δ)
  obtain ⟨t,_,h,P,e⟩ := iter j
  exact ⟨P.shorten (h.elim id fun v => ((div_lt_iff₀ dp).mp hj).le.trans v),e⟩

end
end CoulombR12.Angular
