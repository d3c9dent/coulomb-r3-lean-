import CoulombR12.PathProduct.Recursion

/-! Enlarge the spatial and velocity cut constant once for the whole path, allowing any subset of the unit-scale velocity tests to be omitted. -/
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

theorem dominates (m : MeasurableSet J) (d : J ⊆ Icc (-B.Tbar) B.T)
    (hx : Measurable X) (hv : Measurable V) (hz : Measurable Z) (hu : Measurable U)
    (p q : Scales k) (w : Flags k) (pp : ∀ i, 0 < p i) (qp : ∀ i, 0 < q i)
    (a : Matches B J (w 0) (q 0) V V')
    (b : Matches B J (w (Fin.last k)) (q (Fin.last k)) U U') :
    expectation B J C X V Z U p q w ≤ B.pathExpectation J (enlarge B C) X V' Z U' k p q := by
  induction k generalizing Z U U' with
  | zero =>
    rw [empty,IntervalBackground.pathExpectation]
    exact dominate m (pp 0) (qp 0) a b
  | succ k ih =>
    rw [reduce B J C hx hv hz hu,IntervalBackground.pathExpectation]
    refine lintegral_mono_ae ?_
    filter_upwards [on_support B] with z h
    have x : Measurable (position B z) :=
      (position_m B).comp (measurable_const.prodMk measurable_id)
    have v : Measurable (velocity B z) :=
      (velocity_m B).comp (measurable_const.prodMk measurable_id)
    have pre := ih x v (fun i => p i.castSucc) (fun i => q i.castSucc)
      (fun i => w i.castSucc) (fun i => pp _) (fun i => qp _) a
      (ContactRules.inner _ _ h d)
    exact mul_le_mul pre (dominate m (pp _) (qp _) (ContactRules.inner _ _ h d) b) zero_le zero_le

theorem bound (m : MeasurableSet J) (d : J ⊆ Icc (-B.Tbar) B.T)
    (hx : Measurable X) (hv : Measurable V) (hz : Measurable Z) (hu : Measurable U)
    (p q : Scales k) (w : Flags k) (pp : ∀ i, 0 < p i) (qp : ∀ i, 0 < q i) :
    expectation B J C X V Z U p q w ≤ B.pathExpectation J (enlarge B C)
      X (centre (w 0) (q 0) V) Z (centre (w (Fin.last k)) (q (Fin.last k)) U) k p q :=
  dominates m d hx hv hz hu p q w pp qp (endpoint ..) (endpoint ..)

end
end CoulombR12.PathProduct
