import CoulombR12.MarginalExample.Compact

/-! The signed error for an arbitrary continuous compact symmetric two-particle density. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MarginalExample
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace ContDiff
open CoulombR3.Section4.Marginal (tv tv_le gaps)
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
open PairTest (Pair gap ray shift test diff)
variable {a q u : Pair} {d e : R3} {r s t c C b N : ℝ}
    {A : PhasePoint → R3} {P Q : Measure Pair} {E : Set Pair}
    {f : Pair → ℝ}

/-- The perturbation has the same exchange symmetry as the base law. -/
def perturbed (P : Measure Pair) (e : R3) (r : ℝ) := mix (r^2) P (atoms e r)

lemma atom_pairing (m : ‖e‖ = 1) (rp : 0 < r) :
    Integrable H (atoms e r) ∧ r^2 * (∫ x, H x ∂atoms e r) = 1 := by
  have v := half_int (P:=Measure.dirac (point e r)) (integrable_dirac (by simp))
  refine ⟨v.1,?_⟩
  rw [atoms,v.2,integral_dirac]
  exact atom_value m rp

lemma square (hr : r ∈ Ioc (0:ℝ) 1) : r^2 ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,pow_le_one₀ hr.1.le hr.2⟩

theorem atomic [IsProbabilityMeasure P] (p : symmetric P) (l : Integrable H P)
    (m : ‖e‖ = 1) (hr : r ∈ Ioc (0:ℝ) 1) :
    IsProbabilityMeasure (perturbed P e r) ∧ symmetric (perturbed P e r) ∧
    tv (perturbed P e r) P ≤ r^2 ∧
    (∫ z, H z ∂perturbed P e r) - (∫ z, H z ∂P) = 1-r^2*(∫ z, H z ∂P) := by
  have : IsProbabilityMeasure (atoms e r) := prob_half _
  have h := square hr
  obtain ⟨q,w⟩ := atom_pairing m hr.1
  refine ⟨prob h,symm p (swap_inv _) _,variation h,?_⟩
  rw [perturbed,integrate h l q,w]
  ring

theorem pairing [IsProbabilityMeasure (law f)] (p : symmetric (law f))
    (hc : Continuous f) (hs : HasCompactSupport f) (m : ‖e‖ = 1) (hr : r ∈ Ioc (0:ℝ) 1) :
    IsProbabilityMeasure (perturbed (law f) e r) ∧ symmetric (perturbed (law f) e r) ∧
    tv (perturbed (law f) e r) (law f) ≤ r^2 ∧
    (∫ z, H z ∂perturbed (law f) e r) - (∫ z, H z ∂law f) = 1-r^2*(∫ z, H z ∂law f) :=
  atomic p (integrable hc hs) m hr

end
end CoulombR12.MarginalExample
