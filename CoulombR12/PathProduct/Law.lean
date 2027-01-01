import CoulombR12.PathProduct.Measurable

/-! The finite product law splits into its last phase and an independent shorter path. With no intermediate phases one obtains exactly one test. -/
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

def law (B : IntervalBackground) (k : ℕ) : Measure (Sample k) :=
  Measure.pi (fun _ : Fin k => phaseDensity (B.f 0))

instance law_probability (B : IntervalBackground) (k : ℕ) : IsProbabilityMeasure (law B k) := by
  have : IsProbabilityMeasure (phaseDensity (B.f 0)) := B.hf_prob _ ⟨le_rfl,B.hT.le⟩
  unfold law
  infer_instance

theorem split_last (B : IntervalBackground) {g : Sample (k+1) → ℝ≥0∞} (m : Measurable g) :
    (∫⁻ x, g x ∂law B (k+1)) =
    ∫⁻ z, ∫⁻ x, g (Fin.snoc x z) ∂law B k ∂phaseDensity (B.f 0) := by
  let μ := phaseDensity (B.f 0)
  have : IsProbabilityMeasure μ := B.hf_prob _ ⟨le_rfl,B.hT.le⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => PhasePoint) (Fin.last k)
  have h : MeasurePreserving e (law B (k+1)) (μ.prod (law B k)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) (Fin.last k)
  have r (z : PhasePoint) (x : Sample k) : e.symm (z,x) = Fin.snoc x z := Fin.insertNth_last' z x
  rw [←(h.symm e).lintegral_comp m,lintegral_prod (fun y => g (e.symm y)) (m.comp e.symm.measurable).aemeasurable]
  simp only [r]
  rfl

def expectation (B : IntervalBackground) (J : Set ℝ) (C : ℝ) (X V Z U : ℝ → R3)
    (p q : Scales k) (w : Flags k) :=
  ∫⁻ x, product B J C X V Z U p q w x ∂law B k

theorem empty (B : IntervalBackground) (J : Set ℝ) (C : ℝ) (X V Z U : ℝ → R3)
    (p q : Scales 0) (w : Flags 0) :
    expectation B J C X V Z U p q w = test J (w 0) C (p 0) (q 0) X V Z U := by
  have val (x : Sample 0) :
      product B J C X V Z U p q w x = test J (w 0) C (p 0) (q 0) X V Z U := by
    rw [product,Fin.prod_univ_one,start,start,Fin.cons_zero,Fin.cons_zero]
    have l : (0 : Fin (0+1)) = Fin.last 0 := rfl
    rw [l,terminal,terminal]
  simp only [expectation,val,lintegral_const,measure_univ,mul_one]

end
end CoulombR12.PathProduct
