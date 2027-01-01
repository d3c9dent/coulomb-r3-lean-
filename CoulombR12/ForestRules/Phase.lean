import CoulombR12.ForestRules.Specified

/-! A prescribed unmarked cyclic edge is allowed irrespective of its weight. The list of thresholds is common to both phases. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ForestRules
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph Sync Reduction Reduction.Blocks
variable {V : Type} [Fintype V] {G M : SimpleGraph V}
  {N b₀ b₁ α δ η T : ℝ} {g k : ℕ} {a b : ℕ → ℝ}
  {w : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ} {tag : Sym2 V → Prop}
  {I J : G.Subgraph} {L : List (Sym2 V)} {e : Sym2 V}
attribute [local irreducible] Sync.size
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

variable (p : Data G M w q tag N T δ g k a b α b₀ b₁)

include p in
theorem Data.specified (c : G.Connected)
    (done : Ended N η α b₀ w g k I J)
    (present : ∀ e ∈ cyclic G, e ∉ J.edgeSet → N^(-(4*α)) ≤ w e)
    (heavy : ∀ e ∈ M.edgeSet, N^η < w e)
    (o : J.verts) (cut : Option (Sym2 J.verts))
    (legal : ∀ e, cut = some e → e ∈ cyclic J.coe ∧ ¬tag (embedEdge J e)) :
    Specified G J o M w (low N a) (high N b) a q N g cut tag b₁ := by
  refine p.retain o cut (fun i m => (legal i m).2) ?_
  have z := p.table.rows 0 (by have := p.pos; omega)
  have hp := z.1.trans z.2.1
  have eq : 2*(b₁/2) = b₁ := by ring
  apply Pruning.Explicit.free_bound c o M p.sub w (low N a) (high N b) p.hn hp p.hd p.hu
    done p.rank (p.table.fits p.pos).1 present p.dominant
    (β:=b) (lam:=b₁/2) _ _ _ cut
  · intro e h
    refine ⟨(legal e h).1,?_⟩
    intro he
    apply (legal e h).2
    apply p.paired
    induction e using Sym2.inductionOn with
    | _ i j => exact he
  · intro i hi
    obtain ⟨_,up,lo,bp,bu,s⟩ := p.table.rows i hi
    exact ⟨up,lo,bp,bu.trans_lt p.table.small,s,rfl,rfl,
      (p.profile i hi).2.2.2.1,p.inputs i hi⟩
  · intro e he
    rw [eq]
    exact ⟨p.mass e (p.paired _ he),heavy e he⟩
  intro i hi
  rw [eq]
  exact (p.table.rows i hi).2.2.2.2.1

end
end CoulombR12.ForestRules
