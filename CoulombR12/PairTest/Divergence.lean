import CoulombR12.PairTest.Growth
import CoulombR12.PairTest.Cone

/-! Divergence on the full phase patch from the rescaled kernel. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairTest
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace ContDiff
open CoulombR3.Section4.Marginal (tv tv_le gaps)
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
variable {a q u : Pair} {d e : R3} {r s t c C b N : ℝ}
    {A : PhasePoint → R3} {P Q : Measure Pair} {E : Set Pair}

/-- The exponential moment diverges on every neighborhood of a pair
at the same position with different scores. Any fixed multiple of the
inverse distance may be subtracted from the exponent. -/
theorem divergent (l : E ∈ 𝓝 a) (m : gap a = 0)
    (v : ContinuousAt A a.1) (w : ContinuousAt A a.2)
    (d : diff A a ≠ 0) (np : 0 < N) (C : ℝ) :
    ¬ IntegrableOn (fun q => Real.exp (exponent A N C q)) E := by
  intro j
  obtain ⟨c,b,cp,bp,k⟩ := patch l m v w d np C
  let F := fun q => Real.exp (exponent A N C q)
  obtain ⟨r,h,i⟩ := growth cp bp ((∫ q in E, F q)/mass)
  let U := ball (shift a r (ray (diff A a))) (r*b)
  have u : U ⊆ E := fun y hy => (k r h y hy).1
  have v₀ : (∫ _ in U, Real.exp (c/r^2)) ≤ ∫ y in E, F y := by
    have l₀ : IntegrableOn (fun _ : Pair => Real.exp (c/r^2)) U :=
      integrableOn_const measure_ball_lt_top.ne
    exact (setIntegral_mono_on l₀ (j.mono_set u) measurableSet_ball
      (fun y hy => Real.exp_le_exp.mpr (k r h y hy).2)).trans
        (setIntegral_mono_set j (Eventually.of_forall fun y => (Real.exp_pos _).le)
          (Eventually.of_forall fun _ => @u _))
  unfold U at v₀
  rw [setIntegral_const,smul_eq_mul,size _ (mul_pos h.1 bp)] at v₀
  exact (not_lt_of_ge v₀) (((div_lt_iff₀ mass_pos).mp i).trans_eq (by ring))

end
end CoulombR12.PairTest
