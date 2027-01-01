import CoulombR12.Leaves.Kernel
import CoulombR3.Section3.StartPattern

/-! A physical kernel is included by precomposition with subtraction.
The marked term will use both absolute phases. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open SimpleGraph Counting
namespace CoulombR12.Leaves
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {μ : Measure PhasePoint} [IsProbabilityMeasure μ]

namespace Kernel

def physical {B : ExtendedBackground} (g : Start.Kernel B) : Kernel (Start.law B) where
  f z := g.f (z.2 - z.1)
  even x y := by rw [← neg_sub x y,g.even]
  meas := g.meas.comp (measurable_snd.sub measurable_fst)
  price := g.price
  one := g.one

def sum (g h : Kernel μ) : Kernel μ where
  f z := g.f z + h.f z
  even x y := by rw [g.even x y,h.even x y]
  meas := g.meas.add h.meas
  price := g.price + h.price
  one x := by
    rw [lintegral_add_left (show Measurable (fun y => g.f (y,x)) from g.meas.comp (measurable_id.prodMk measurable_const))]
    exact add_le_add (g.one x) (h.one x)

def scale (g : Kernel μ) (c : ℝ≥0∞) : Kernel μ where
  f z := c * g.f z
  even x y := by rw [g.even x y]
  meas := g.meas.const_mul _
  price := c * g.price
  one x := by
    rw [lintegral_const_mul _ (show Measurable (fun y => g.f (y,x)) from g.meas.comp (measurable_id.prodMk measurable_const))]
    exact mul_le_mul_right (g.one x) _

end Kernel
end
end CoulombR12.Leaves
