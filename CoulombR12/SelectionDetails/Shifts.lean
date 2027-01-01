import CoulombR12.SelectionDetails.Budget

/-! Both sum inequalities, for equality at the hitting rank and for the specified unstamped seed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SelectionDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m K R n q : ℕ}
  {N δ α ε c B L : ℝ}
local notation "Graph" => ConnStampedSubgraph G (Fin m)

def Class (F : Finset (Sym2 V)) (A : G.Subgraph) (W : Graph → ℝ)
    (R K : ℕ) (N δ α : ℝ) (a s : ℕ → ℝ) :=
  (∃ i ≤ R, A = ⊥ ∧ rankSum F W i = N ^ rankThreshold K δ i ∧
    a = plain29 i ∧ s = fun _ => N^(-4/(K:ℝ))) ∨
  (a = tilt29 N α (seedRank29 F A) ∧ s = fun _ => N^(-4*α))

theorem shifts (F : Finset (Sym2 V)) (A : G.Subgraph) (W : Graph → ℝ) (hw : ∀ X, 0 ≤ W X)
    (hn : 1 < N) (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
    (gap : ∀ j < R, α < rankThreshold K δ j - rankThreshold K δ (j+1))
    (hp : 0 < α) (hz : ∀ j ≤ R, rankSum F W j ≤ N ^ rankThreshold K δ j)
    (a s : ℕ → ℝ) (cases : Class F A W R K N δ α a s) :
    (∀ j, up F A W R a j ≤ N^(-α*(j:ℝ))*selectionZ F A R a W) ∧
    (∀ i ≤ 2, down F A W R a s i ≤
      N^(-min (1/(K:ℝ)) (2*α))*selectionZ F A R a W) := by
  rcases cases with ⟨q,hq,rfl,eq,rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨up_plain F hw hn hk hd hu gap hz hq eq,
      down_plain F hw hn hk hd hu gap hz hq eq⟩
  · exact ⟨up_tilt F A hw (by linarith) α _ R,down_tilt F A hw hn hp _ R K⟩

theorem seed (F : Finset (Sym2 V)) (A : G.Subgraph) (W : Graph → ℝ)
    (R : ℕ) (N α : ℝ) :
    selectionZ F A R (tilt29 N α (seedRank29 F A)) W =
      ∑ X : Graph with A ≤ X.1.sub ∧ stampedRank F X.1 ≤ R,
        W X * N^(α*((stampedRank F X.1:ℝ)-seedRank29 F A)) := by
  unfold selectionZ specifiedRankSum tilt29
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_filter]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases h : A ≤ X.1.sub
  · simp [h,mul_comm]
  · simp [h]

end
end CoulombR12.SelectionDetails
