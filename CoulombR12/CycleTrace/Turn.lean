import CoulombR12.CycleTrace.Overlap

/-! Integrating over vertex phases first turns edge overlaps into a cyclic product of transitions. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTrace
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag TreeVolume
set_option linter.unusedSectionVars false
variable {V X : Type} [Fintype V] [DecidableEq V] {c : Circuit V}
  {i j : V} {s : Finset V} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]
  {A B : V → Y × X → ℝ≥0∞}

def crossing (c : Circuit V) (ν : Measure Y) (A B : V → Y × X → ℝ≥0∞) (b : V) :=
  gram ν (adjoint (A b)) (adjoint (B (c.after b)))

def tests (c : Circuit V) (μ : Measure X) (A B : V → Y × X → ℝ≥0∞) (y : V → Y) :=
  ∏ b, gram μ (A b) (B b) (y b,y (c.pred b))

theorem turn (c : Circuit V) (ν : Measure Y) [SigmaFinite ν] (μ : Measure X) [SigmaFinite μ]
    (m : ∀ b, Measurable (A b)) (n : ∀ b, Measurable (B b)) :
    (∫⁻ y, tests c μ A B y ∂Measure.pi (fun _ => ν)) =
      ∫⁻ x, part c (crossing c ν A B) Finset.univ x ∂Measure.pi (fun _ => μ) := by
  let w := fun (y : V → Y) (x : V → X) => ∏ b, A b (y b,x b) * B b (y (c.pred b),x b)
  have mw : Measurable (uncurry w) := Finset.measurable_prod _ fun b _ =>
    ((m b).comp (((measurable_pi_apply b).comp measurable_fst).prodMk
      ((measurable_pi_apply b).comp measurable_snd))).mul
    ((n b).comp (((measurable_pi_apply _).comp measurable_fst).prodMk
      ((measurable_pi_apply b).comp measurable_snd)))
  calc
    _ = ∫⁻ y, ∫⁻ x, w y x ∂Measure.pi (fun _ => μ) ∂Measure.pi (fun _ => ν) := by
      exact lintegral_congr fun y => (tensor (fun _ => μ)
        (fun b t => A b (y b,t) * B b (y (c.pred b),t))
        (fun b => ((m b).comp (measurable_const.prodMk measurable_id)).mul
          ((n b).comp (measurable_const.prodMk measurable_id)))).symm
    _ = ∫⁻ x, ∫⁻ y, w y x ∂Measure.pi (fun _ => ν) ∂Measure.pi (fun _ => μ) :=
      lintegral_lintegral_swap mw.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro x
      refine Eq.trans ?_ (tensor (fun _ => ν)
        (fun b t => A b (t,x b) * B (c.after b) (t,x (c.after b)))
        (fun b => ((m b).comp (measurable_id.prodMk measurable_const)).mul
          ((n _).comp (measurable_id.prodMk measurable_const))))
      apply lintegral_congr
      intro y
      unfold w
      rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
      apply congrArg (_ * ·)
      exact Fintype.prod_equiv c.pred _ _ (fun b => by rw [Circuit.after_before])

lemma turns (c : Circuit V) (h : ∀ b, Both ν μ (A b)) (g : ∀ b, Both ν μ (B b)) : Contract μ (crossing c ν A B) := by
  have a (b : V) : Both μ μ (crossing c ν A B b) :=
    (h b).flip.gram (g _).flip
  exact ⟨fun b => (a b).m,fun b => (a b).row,fun b => (a b).col⟩

end
end CoulombR12.CycleTrace
