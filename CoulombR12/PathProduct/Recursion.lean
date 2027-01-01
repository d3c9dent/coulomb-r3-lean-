import CoulombR12.PathProduct.Law

/-! Tonelli identifies the independent product with the iterated integral in the path lemma, including its exact last-edge indexing. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.PathProduct
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2
open scoped Interval
open ProbabilityTheory
variable {B : IntervalBackground} {C p q p' q' s t b D L R lam : ℝ}
  {X V Z U V' U' : ℝ → R3} {J : Set ℝ} {z : PhasePoint}
  {skip left right : Bool} {k n : ℕ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
open ContactRules
variable {α : Type} {F : PhasePoint → α} {A Z₀ : α} {u : Fin k → PhasePoint}

theorem reduce (B : IntervalBackground) (J : Set ℝ) (C : ℝ)
    (hx : Measurable X) (hv : Measurable V) (hz : Measurable Z) (hu : Measurable U)
    (p q : Scales (k+1)) (w : Flags (k+1)) :
    expectation B J C X V Z U p q w =
      ∫⁻ z, expectation B J C X V (position B z) (velocity B z)
        (fun i => p i.castSucc) (fun i => q i.castSucc) (fun i => w i.castSucc) *
      test J (w (Fin.last (k+1))) C (p (Fin.last (k+1))) (q (Fin.last (k+1)))
        (position B z) (velocity B z) Z U ∂phaseDensity (B.f 0) := by
  rw [expectation,split_last B (product_m hx hv hz hu p q w)]
  apply lintegral_congr
  intro z
  have a : Measurable (position B z) :=
    (position_m B).comp (measurable_const.prodMk measurable_id)
  have b : Measurable (velocity B z) :=
    (velocity_m B).comp (measurable_const.prodMk measurable_id)
  simp only [step]
  rw [lintegral_mul_const _ (product_m hx hv a b _ _ _)]
  rfl

theorem expectation_eq (B : IntervalBackground) (J : Set ℝ) (C : ℝ)
    (hx : Measurable X) (hv : Measurable V) (hz : Measurable Z) (hu : Measurable U)
    (p q : Scales k) :
    expectation B J C X V Z U p q (fun _ => false) =
      B.pathExpectation J C X V Z U k p q := by
  induction k generalizing Z U with
  | zero => rw [empty,exact_test,IntervalBackground.pathExpectation]
  | succ k ih =>
    rw [reduce B J C hx hv hz hu,IntervalBackground.pathExpectation]
    apply lintegral_congr
    intro z
    have a : Measurable (position B z) :=
      (position_m B).comp (measurable_const.prodMk measurable_id)
    have b : Measurable (velocity B z) :=
      (velocity_m B).comp (measurable_const.prodMk measurable_id)
    rw [ih a b,exact_test]
    rfl

end
end CoulombR12.PathProduct
