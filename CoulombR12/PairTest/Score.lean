import CoulombR12.PairTest.Divergence

/-! The velocity score is used only where the comparison density is positive. -/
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

def score (g : PhasePoint → ℝ) (z : PhasePoint) : R3 :=
  (InnerProductSpace.toDual ℝ R3).symm
    ((fderiv ℝ (fun x => Real.log (g x)) z).comp (ContinuousLinearMap.inr ℝ R3 R3))

variable {g : PhasePoint → ℝ} {z : PhasePoint}

lemma gradient (h : ContDiffAt ℝ 1 g z) (p : 0 < g z) (v : R3) :
    ⟪score g z,v⟫ = fderiv ℝ (fun u : R3 => Real.log (g (z.1,u))) z.2 v := by
  have u := ((h.log p.ne').differentiableAt (by norm_num)).hasFDerivAt
  have t := u.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  rw [← InnerProductSpace.toDual_apply_apply,score,LinearIsometryEquiv.apply_symm_apply]
  exact (congrArg (fun L : R3 →L[ℝ] ℝ => L v) t.fderiv).symm

lemma score_cont (h : ContDiffAt ℝ 1 g z) (p : 0 < g z) :
    ContinuousAt (score g) z := by
  have t := (h.log p.ne').continuousAt_fderiv (by norm_num)
  have q := t.clm_comp (continuousAt_const (y:=ContinuousLinearMap.inr ℝ R3 R3))
  unfold score
  exact ((InnerProductSpace.toDual ℝ R3).symm.continuous.tendsto _).comp q

/-- Positive C¹ germs at the two phases suffice. No logarithmic derivative
at the support boundary or assumptions elsewhere are made. -/
theorem exponential_obstruction (l : E ∈ 𝓝 a) (m : a.1.1 = a.2.1)
    (v : ContDiffAt ℝ 1 g a.1) (w : ContDiffAt ℝ 1 g a.2)
    (v₀ : 0 < g a.1) (w₀ : 0 < g a.2)
    (d : score g a.1 ≠ score g a.2) (np : 0 < N) (C : ℝ) :
    ¬ IntegrableOn (fun q => Real.exp (test (score g) q/N - C/(N*‖gap q‖))) E :=
  divergent l (sub_eq_zero.mpr m) (score_cont v v₀) (score_cont w w₀) (sub_ne_zero.mpr d) np C

end
end CoulombR12.PairTest
