import CoulombR12.PairTest.Score

/-! The exponential moment itself equals infinity. -/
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

/-- The assertion as an extended integral, including the case of a
nonmeasurable patch. Positivity of the score difference is obtained by
choosing the direction of the displacement. -/
theorem infinite (l : E ∈ 𝓝 a) (m : gap a = 0)
    (v : ContinuousAt A a.1) (w : ContinuousAt A a.2)
    (d : diff A a ≠ 0) (np : 0 < N) (C : ℝ) :
    (∫⁻ q in E, ENNReal.ofReal (Real.exp (exponent A N C q))) = ⊤ := by
  let H q := ENNReal.ofReal (Real.exp (exponent A N C q))
  change (∫⁻ q in E, H q) = ⊤
  by_contra h
  obtain ⟨c,b,cp,bp,k⟩ := patch l m v w d np C
  obtain ⟨r,h₁,i⟩ := growth cp bp ((∫⁻ q in E, H q).toReal / mass)
  let U := ball (shift a r (ray (diff A a))) (r*b)
  have u : U ⊆ E := fun y hy => (k r h₁ y hy).1
  have v₀ : (∫⁻ _ in U, ENNReal.ofReal (Real.exp (c/r^2))) ≤ ∫⁻ q in E, H q := by
    refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono u le_rfl) (le_refl _))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet U from measurableSet_ball)] with y hy
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (k r h₁ y hy).2)
  have vv := ENNReal.toReal_mono h v₀
  rw [setLIntegral_const,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at vv
  change Real.exp (c/r^2) * volume.real U ≤ _ at vv
  unfold U at vv
  rw [size _ (mul_pos h₁.1 bp)] at vv
  exact (not_lt_of_ge vv) (((div_lt_iff₀ mass_pos).mp i).trans_eq (by ring))

theorem score_infinite {g : PhasePoint → ℝ} (l : E ∈ 𝓝 a) (m : a.1.1 = a.2.1)
    (v : ContDiffAt ℝ 1 g a.1) (w : ContDiffAt ℝ 1 g a.2)
    (v₀ : 0 < g a.1) (w₀ : 0 < g a.2)
    (d : score g a.1 ≠ score g a.2) (np : 0 < N) (C : ℝ) :
    (∫⁻ q in E, ENNReal.ofReal (Real.exp (test (score g) q/N - C/(N*‖gap q‖)))) = ⊤ :=
  infinite l (sub_eq_zero.mpr m) (score_cont v v₀) (score_cont w w₀) (sub_ne_zero.mpr d) np C

end
end CoulombR12.PairTest
