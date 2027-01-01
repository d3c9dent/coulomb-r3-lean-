import CoulombR12.ConcentrationDetails.Actual
import CoulombR12.Detail.Net

/-! A table of individual representative probes for each prefix and scale. Every row is an actual admissible trajectory. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.NetDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open ProbeDetails
open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D γ δ : ℝ} {i : Fin k} {X V : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]

structure Representative (B : VlasovBackground) (K n : ℕ) (R s : ℝ) where
  k : ℕ
  group : GroupSystem k
  valid : Probe B n K R s group
  index : Fin k

def Representative.x (z : Representative B K n R s) := z.group.x z.index
def Representative.v (z : Representative B K n R s) := z.group.v z.index

def Estimate (X V : ℝ → R3) (C : ℝ) (z : Representative B K n R s) :=
  (∀ t ∈ Icc 0 s, ‖X t-z.x t‖ ≤ R/10) ∧
  (∀ t ∈ Icc 0 s, ‖V t-z.v t‖ ≤ C*R*(probeLog n)^2)

structure Table (B : VlasovBackground) (K n : ℕ) (R s C D : ℝ) where
  size : ℕ
  row : Fin size → Representative B K n R s
  bound : (size:ℝ) ≤ Real.exp (D * (probeLog n)^2)
  cover : ∀ {k} (P : GroupSystem k), Probe B n K R s P →
    ∀ i, ∃ l, Estimate (P.x i) (P.v i) C (row l)

end
end CoulombR12.NetDetails
