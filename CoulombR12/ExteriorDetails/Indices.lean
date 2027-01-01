import CoulombR12.ExteriorResponse.Outside
import CoulombR12.StampJoin.Sharp
import CoulombR12.SupportSums.Relative

/-! The joint choice of epsilon and the actual repeat and size thresholds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ExteriorDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 CoulombR3.Section3 Exterior
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m k R n j l : ℕ}
    {M c B L ε N α η σ δ T C : ℝ} {H D : StampedSubgraph G (Fin m)}
    {F : Finset (Sym2 V)} {w : Sym2 V → ℝ}

open Coordinates Passages Section2.Sync

theorem epsilon (w : Coordinates.Range) (he : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Scales.Tiny w ε ∧
      0 < ε ∧ ε < min (min w.σ w.α) η/100 := by
  have hp : 0 < min (min w.σ w.α) η/100 := by positivity [w.lower,w.ha]
  filter_upwards [Scales.small w, self_mem_nhdsWithin, nhdsWithin_le_nhds
    (gt_mem_nhds hp)] with ε t e h
  exact ⟨t,e,h⟩

theorem indices {P Q : GroupSystem n} (T : Twin P Q) (w : Coordinates.Range)
    (B : VlasovBackground) (A : Graph.Settings) (H : Full n) (c : ℝ) :
    let rule := ExteriorBounds.rules T w B A H c
    rule.M = ⌈40/w.σ⌉₊ ∧ 40 ≤ (rule.M:ℝ)*w.σ ∧ rule.n = ⌈c*Real.log n⌉₊ :=
  ⟨rfl,(div_le_iff₀ w.lower).mp (Nat.le_ceil _),rfl⟩

end
end CoulombR12.ExteriorDetails
