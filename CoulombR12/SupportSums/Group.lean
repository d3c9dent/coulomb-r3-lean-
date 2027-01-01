import CoulombR12.SupportSums.Price

/-! Support sums grouped exactly once per unstamped graph. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SupportSums
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    {M c B N ε C : ℝ} {n j k : ℕ} {w : Sym2 V → ℝ} {wl : Sym2 V → Fin m → ℝ}
    {H : ExteriorStamp G m} {F : Finset (Sym2 V)}

/-- Permitted lists can depend on the entire added graph, independently
in the two histories. -/
def mass (M : ℝ) (w : Sym2 V → ℝ) (wl : Sym2 V → Fin m → ℝ)
    (allow : StampedSubgraph G (Fin m) → Prop) (D : G.Subgraph) : ℝ :=
  capFactor M w D *
    ∑ X : StampedSubgraph G (Fin m) with X.sub = D ∧ allow X, edgeWeightProd wl X

lemma regroup (allow : StampedSubgraph G (Fin m) → Prop) (S : Finset G.Subgraph) :
    ∑ D ∈ S, mass M w wl allow D =
      ∑ X : StampedSubgraph G (Fin m) with X.sub ∈ S ∧ allow X,
        capFactor M w X.sub * edgeWeightProd wl X := by
  unfold mass
  simp only [Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  by_cases h : allow X
  · simp [h,mul_ite]
  · simp [h]

lemma mass_nonneg (hwl : ∀ e l, 0 ≤ wl e l)
    (allow : StampedSubgraph G (Fin m) → Prop) (D : G.Subgraph) :
    0 ≤ mass M w wl allow D :=
  mul_nonneg (capFactor_pos _ _ _).le (Finset.sum_nonneg fun X _ =>
    edgeWeightProd_nonneg _ hwl X)

end
end CoulombR12.SupportSums
