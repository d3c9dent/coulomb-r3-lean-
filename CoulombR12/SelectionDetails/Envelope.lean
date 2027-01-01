import CoulombR12.SelectionDetails.SelectionCost
import CoulombR12.SelectionDetails.Vanishing

/-! The graph-independent bound used for extension and deletion, with the manuscript quantifiers. -/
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

/-- The single envelope is independent of the graph, weights, stamp set
and the hitting rank or seed. -/
theorem selection {K R : ℕ} (hk : 10 ≤ K) {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/10)
    (gap : ∀ j < R, α < rankThreshold K δ j - rankThreshold K δ (j+1))
    (hp : 0 < α) (hr : α*R < 1) (he : 0 < ε) (hl : ε < α/10)
    (hc : 0 < c) (hc' : 300*c*Real.log 2 < ε/2) (hR : 0 < R) :
    let b := min (1/(K:ℝ)) (2*α)
    let f := fun N : ℝ => constant R * majorant ⌊300*c*Real.log N⌋₊ N ε b
    Tendsto f atTop (𝓝 0) ∧
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {m : ℕ} (F : Finset (Sym2 V))
      (A : G.Subgraph) (W : ConnStampedSubgraph G (Fin m) → ℝ), (∀ X, 0 ≤ W X) →
    ∀ N, 1 < N → (∀ j ≤ R, rankSum F W j ≤ N ^ rankThreshold K δ j) →
    ∀ a s, Class F A W R K N δ α a s → N^(-30:ℝ) ≤ selectionZ F A R a W →
      selectionBound F A R ⌊300*c*Real.log N⌋₊ a W (cutoff29 N α ε (rankThreshold K δ)) s ≤
        f N := by
  intro b f
  have h1 : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have h2 : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have h3 : ε ≤ 9 := by linarith [le_mul_of_one_le_right hp.le h1]
  refine ⟨negligible R he h3 (lt_min (by positivity) (by positivity)) hc hc',?_⟩
  intro V _ G m F A W hw N hn hz a s cases low
  exact (cost F A W hw hn hk hd hu gap hp hr hz a s cases low ε _).trans
    (fee_le R _ (by linarith) _ b)

end
end CoulombR12.SelectionDetails
