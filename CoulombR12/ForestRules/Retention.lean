import CoulombR12.ForestRules.Table

/-! Every omitted heavy edge other than the prescription is synchronized. All marks are retained, whether contracted or left single. -/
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

def SyncCycle (G U : SimpleGraph V) (w : Sym2 V → ℝ) (q : Sym2 V → ℝ → ℝ)
    (tag : Sym2 V → Prop) (N : ℝ) (a : ℕ → ℝ) (g : ℕ) (e : Sym2 V) :=
  ∃ j < 2*g, ∃ C : Finset (Sym2 V), ∃ he : e ∈ C, loopSet G C ∧
    (∀ f ∈ C, f ≠ e → f ∈ U.edgeSet ∧ w e ≤ w f) ∧
    cycleSpan q C ⟨e,he⟩ * w e ≤ N^(-(2*a j)) ∧ ∀ f ∈ C, ¬tag f

def Kept (G : SimpleGraph V) (w : Sym2 V → ℝ) (q : Sym2 V → ℝ → ℝ)
    (tag : Sym2 V → Prop) (N b₁ : ℝ) (a : ℕ → ℝ) (g : ℕ)
    (L : List (Sym2 V)) (o : Option (Sym2 V)) :=
  let U := G.deleteEdges {e | e ∈ L}
  (∀ e ∈ G.edgeSet, tag e → e ∈ U.edgeSet) ∧
  (∀ e ∈ L, o ≠ some e → N^b₁ < w e → SyncCycle G U w q tag N a g e) ∧
  ∀ e ∈ G.edgeSet, e ∉ (restoreBridges G L).edgeSet → o ≠ some e →
    ∀ θ : ℝ, b₁ ≤ θ → N^θ < w e → SyncCycle G U w q tag N a g e

namespace Data
include p

theorem pos : 0 < g := (Nat.zero_le _).trans_lt p.rank

theorem top : 0 < b₁ := by
  obtain ⟨_,_,_,bp,h,_⟩ := p.table.rows 0 (by have := p.pos; omega)
  exact bp.trans_le h

theorem profile : Blocks.Profile G M w q g N δ (low N a) (high N b) a b := by
  intro i hi
  obtain ⟨ap,_,_,bp,bu,_⟩ := p.table.rows i hi
  refine ⟨bp,bu.trans_lt p.table.small,rfl,
    Real.rpow_le_rpow_of_exponent_le p.hn.le (show -a i ≤ b i by linarith),?_,p.inputs i hi⟩
  intro e he
  exact (Real.rpow_le_rpow_of_exponent_le p.hn.le bu).trans_lt (p.mass _ (p.paired e he))

theorem sync {U : SimpleGraph V} {i j : ℕ}
    (d : Indexed G U w q (low N a) (high N b) (delay N a) i j e)
    (h : j ≤ 2*g) (z : N^b₁ < w e) : SyncCycle G U w q tag N a g e := by
  have m (r) (_ : i ≤ r) (l : r < j) : low N a r ≤ high N b r ∧ high N b r < w e := by
    have v := l.trans_le h
    exact ⟨(p.profile r v).2.2.2.1,
      (Real.rpow_le_rpow_of_exponent_le p.hn.le (p.table.rows r v).2.2.2.2.1).trans_lt z⟩
  obtain ⟨r,_,rl,C,he,c,t,s⟩ := heavy_outside d m
  refine ⟨r,rl.trans_le h,C,he,c,t,s,?_⟩
  have one := (Real.one_le_rpow p.hn.le p.top.le).trans z.le
  have upper := (le_mul_of_one_le_right (cycleSpan_nonneg q p.monotone C ⟨e,he⟩) one).trans s
  intro f hf marked
  exact (p.time r (rl.trans_le h)).not_ge
    (((p.width f marked).trans (span_controls p.monotone ⟨e,he⟩ hf).1).trans upper)

theorem kept {o : Option (Sym2 V)}
    (off : ∀ i, o = some i → ¬tag i)
    (indices : ∀ e ∈ L, o ≠ some e → Indexed G (G.deleteEdges {x | x ∈ L}) w q
      (low N a) (high N b) (delay N a) 0 (2*g) e) :
    Kept G w q tag N b₁ a g L o := by
  have h (e) (m : e ∈ L) (ne : o ≠ some e) (z : N^b₁ < w e) :=
    p.sync (indices e m ne) le_rfl z
  refine ⟨?_,h,?_⟩
  · intro e he mark
    have ne : o ≠ some e := fun eq => off _ eq mark
    have n : e ∉ L := by
      intro m
      obtain ⟨_,_,_,v,_,_,_,s⟩ := h _ m ne (p.mass e mark)
      exact s _ v mark
    rw [edgeSet_deleteEdges]
    exact ⟨he,n⟩
  intro e he m ne θ u z
  have n : e ∈ L := by
    by_contra y
    apply m
    apply edgeSet_mono (survive G L)
    rw [edgeSet_deleteEdges]
    exact ⟨he,y⟩
  exact h e n ne ((Real.rpow_le_rpow_of_exponent_le p.hn.le u).trans_lt z)
end Data

end
end CoulombR12.ForestRules
