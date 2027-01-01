import CoulombR12.CycleTrace.Two
import CoulombR3.Section3.VolumeTensor

/-! Nonnegative observation kernels and their transposes. -/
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

def gram (μ : Measure X) (A B : Y × X → ℝ≥0∞) (z : Y × Y) :=
  ∫⁻ t, A (z.1,t) * B (z.2,t) ∂μ

def adjoint (A : Y × X → ℝ≥0∞) : X × Y → ℝ≥0∞ := A ∘ Prod.swap

lemma gram_meas (μ : Measure X) [SigmaFinite μ] (ma : Measurable A) (mb : Measurable B) :
    Measurable (gram μ A B) := by
  have m : Measurable (fun z : (Y × Y) × X => A (z.1.1,z.2) * B (z.1.2,z.2)) :=
    (ma.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (mb.comp (measurable_fst.snd.prodMk measurable_snd))
  exact m.lintegral_prod_right

lemma gram_joint {T : Type} [MeasurableSpace T] (μ : Measure X) [SigmaFinite μ]
    {A B : T → Y × X → ℝ≥0∞}
    (ma : Measurable fun z : T × Y × X => A z.1 z.2)
    (mb : Measurable fun z : T × Y × X => B z.1 z.2) :
    Measurable (fun z : T × Y × Y => gram μ (A z.1) (B z.1) z.2) := by
  have m : Measurable (fun z : (T × Y × Y) × X =>
      A z.1.1 (z.1.2.1,z.2) * B z.1.1 (z.1.2.2,z.2)) :=
    (ma.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))).mul
      (mb.comp (measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd)))
  exact m.lintegral_prod_right

structure Both (ν : Measure Y) (μ : Measure X) (A : Y × X → ℝ≥0∞) : Prop where
  m : Measurable A
  row : ∀ x, (∫⁻ y, A (y,x) ∂ν) ≤ 1
  col : ∀ y, (∫⁻ x, A (y,x) ∂μ) ≤ 1

lemma Both.flip (a : Both ν μ A) : Both μ ν (adjoint A) :=
  ⟨a.m.comp measurable_swap,a.col,a.row⟩

lemma Both.gram (a : Both ν μ A) (b : Both ν μ B) : Both ν ν (gram μ A B) := by
  refine ⟨gram_meas μ a.m b.m,?_,?_⟩
  · intro v
    unfold CycleTrace.gram
    rw [lintegral_lintegral_swap (f:=fun y t => A (y,t) * B (v,t))
      (show Measurable (fun z : Y × X => A z * B (v,z.2)) from
        a.m.mul (b.m.comp (measurable_const.prodMk measurable_snd))).aemeasurable]
    refine le_trans (lintegral_mono ?_) (b.col v)
    intro t
    dsimp only
    rw [lintegral_mul_const (f:=fun y => A (y,t)) _ (a.m.comp (measurable_id.prodMk measurable_const))]
    exact (mul_le_mul' (a.row _) le_rfl).trans_eq (one_mul _)
  intro u
  unfold CycleTrace.gram
  rw [lintegral_lintegral_swap (f:=fun y t => A (u,t) * B (y,t))
    (show Measurable (fun z : Y × X => A (u,z.2) * B z) from
      (a.m.comp (measurable_const.prodMk measurable_snd)).mul b.m).aemeasurable]
  refine le_trans (lintegral_mono ?_) (a.col u)
  intro t
  dsimp only
  rw [lintegral_const_mul (f:=fun y => B (y,t)) _ (b.m.comp (measurable_id.prodMk measurable_const))]
  exact (mul_le_mul' le_rfl (b.row _)).trans_eq (mul_one _)

end
end CoulombR12.CycleTrace
