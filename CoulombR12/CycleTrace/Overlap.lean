import CoulombR12.CycleTrace.Gram

/-! Tonelli identity for a transition square, retaining both launch phases. -/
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
  {A B : Y × X → ℝ≥0∞}

theorem overlap (ν : Measure Y) [SigmaFinite ν] (μ : Measure X) [SigmaFinite μ]
    (ma : Measurable A) (mb : Measurable B) :
    hs μ (gram ν (adjoint A) (adjoint B)) =
    ∫⁻ y, gram μ A A y * gram μ B B y ∂ν.prod ν := by
  let f := fun (x : X × X) y => A (y,x.1) * B (y,x.2)
  have mf (x) : Measurable (f x) :=
    (ma.comp (measurable_id.prodMk measurable_const)).mul
      (mb.comp (measurable_id.prodMk measurable_const))
  let w := fun (x : X × X) (y : Y × Y) => f x y.1 * f x y.2
  have mw : Measurable (uncurry w) :=
    ((ma.comp (measurable_snd.fst.prodMk measurable_fst.fst)).mul
      (mb.comp (measurable_snd.fst.prodMk measurable_fst.snd))).mul
      ((ma.comp (measurable_snd.snd.prodMk measurable_fst.fst)).mul
        (mb.comp (measurable_snd.snd.prodMk measurable_fst.snd)))
  have m := gram_meas ν (ma.comp measurable_swap) (mb.comp measurable_swap)
  unfold hs
  rw [←lintegral_prod (fun x => gram ν (adjoint A) (adjoint B) x ^ 2)
    (m.pow_const (2:ℕ)).aemeasurable]
  calc
    _ = ∫⁻ x, ∫⁻ y, w x y ∂ν.prod ν ∂μ.prod μ := by
      apply lintegral_congr
      intro x
      exact (pow_two _).trans
        (lintegral_prod_mul (μ:=ν) (ν:=ν) (mf x).aemeasurable (mf x).aemeasurable).symm
    _ = ∫⁻ y, ∫⁻ x, w x y ∂μ.prod μ ∂ν.prod ν := lintegral_lintegral_swap mw.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      have h (a : Y × X → ℝ≥0∞) (m : Measurable a) :
          Measurable (fun t => a (y.1,t) * a (y.2,t)) :=
        (m.comp (measurable_const.prodMk measurable_id)).mul
          (m.comp (measurable_const.prodMk measurable_id))
      exact (lintegral_congr (μ:=μ.prod μ) (fun x =>
        mul_mul_mul_comm (A (y.1,x.1)) (B (y.1,x.2)) (A (y.2,x.1)) (B (y.2,x.2)))).trans
        (lintegral_prod_mul (h A ma).aemeasurable (h B mb).aemeasurable)

end
end CoulombR12.CycleTrace
