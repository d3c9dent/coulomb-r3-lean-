import CoulombR3.Section2.DominantLaw

/-! The two unnormalised graph families and the normalization on their full finite support. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.SelectedMass
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph
set_option synthInstance.maxSize 8192
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "𝓗" => ConnStampedSubgraph G (Fin m)

def term (F : Finset (Sym2 V)) (A : G.Subgraph) (R : ℕ) (a : ℕ → ℝ) (W : 𝓗 → ℝ) (H : 𝓗) :=
  if A ≤ H.1.sub ∧ stampedRank F H.1 ≤ R then a (stampedRank F H.1) * W H else 0

theorem total (F : Finset (Sym2 V)) (A : G.Subgraph) (R : ℕ) (a : ℕ → ℝ) (W : 𝓗 → ℝ) :
    ∑ H, term F A R a W H = selectionZ F A R a W := by
  unfold selectionZ specifiedRankSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H _
  by_cases h : A ≤ H.1.sub
  · simp [h,term,Finset.sum_ite_eq]
  · simp [h,term]

omit [Fintype V] in
theorem plain (F : Finset (Sym2 V)) {R i : ℕ} (hi : i ≤ R) (W : 𝓗 → ℝ) (H : 𝓗) :
    term F ⊥ R (plain29 i) W H = if stampedRank F H.1 = i then W H else 0 := by
  by_cases h : stampedRank F H.1 = i
  · simp [term,h,plain29,hi]
  · simp [term,h,plain29]

omit [Fintype V] in
theorem specified (F : Finset (Sym2 V)) (A : G.Subgraph) (R : ℕ) (N α : ℝ) (W : 𝓗 → ℝ)
    (H : 𝓗) :
    term F A R (tilt29 N α (seedRank29 F A)) W H =
      if A ≤ H.1.sub ∧ stampedRank F H.1 ≤ R then
        W H * N ^ (α * ((stampedRank F H.1 : ℝ) - seedRank29 F A)) else 0 := by
  simp [term,tilt29,mul_comm]

theorem normalized (F : Finset (Sym2 V)) (A : G.Subgraph) (R : ℕ) (a : ℕ → ℝ) (W : 𝓗 → ℝ)
    (H : 𝓗) :
    selectionMass F A R a W H = term F A R a W H / ∑ K, term F A R a W K := by
  rw [total]
  unfold selectionMass term
  split <;> simp

end
end CoulombR12.SelectedMass
