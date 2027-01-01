import CoulombR12.ForestRules.Retention

/-! Single list and rooted forest with the recorded priority, orientation and chord tests for the plain graph. -/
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

local instance (priority := high) labelEq (G M : SimpleGraph V) : DecidableEq (Live G M) :=
  fun x y => Classical.propDecidable (x = y)

variable (p : Data G M w q tag N T δ g k a b α b₀ b₁)

omit [Fintype V] in
lemma enlarge_index {U : SimpleGraph V} {i j : ℕ} (d :
    Indexed G U w q (low N a) (high N b) (delay N a) i j e) (l : j ≤ 2*g) :
    Indexed G U w q (low N a) (high N b) (delay N a) 0 (2*g) e := by
  obtain ⟨r,_,h,t⟩ := d
  exact ⟨r,Nat.zero_le _,h.trans_le l,t⟩

def Plain (G M : SimpleGraph V) (w : Sym2 V → ℝ) (q : Sym2 V → ℝ → ℝ)
    (tag : Sym2 V → Prop) (N b₁ : ℝ) (a b : ℕ → ℝ) (g : ℕ) :=
  ∃ L : List (Sym2 V), L.Nodup ∧ L.length < 2*g ∧
    M ≤ G.deleteEdges {e | e ∈ L} ∧ (G.deleteEdges {e | e ∈ L}).IsAcyclic ∧
    (restoreBridges G L).IsTree ∧ Kept G w q tag N b₁ a g L none ∧
    ∃ z, Assignment (G.deleteEdges {e | e ∈ L}) z ∧
      Sealed G M w q N (low N a) (high N b) a 0 L z

include p in
theorem Data.plain (c : G.Connected) : Plain G M w q tag N b₁ a b g := by
  have mt := peak_matching p.sub p.dominant
  obtain ⟨L,h,n,len,m,ac,t⟩ := scheduled_forest c p.sub w (protected_peak p.dominant) none
    (low N a) (high N b) 0
  have bound : L.length < 2*g := by have := p.rank; omega
  refine ⟨L,n,bound,m,ac,t,?_,seal_plain p.sub mt p.hn p.hd p.hu p.rank p.profile (by omega) h⟩
  refine p.kept (o:=none) (fun _ q => nomatch q) ?_
  obtain ⟨S,P,j,_,s,_⟩ := h
  change Schedule G M none w (low N a) (high N b) 0 S L j at s
  obtain ⟨R,eq,_,_⟩ := journal s
  let U := Finset.univ \ R.toFinset
  have stay (e : Live G M) (_ : e ∈ S) (ne : e.val ∉ L) : e ∈ U := by
    rw [eq,List.mem_map_of_injective Subtype.val_injective] at ne
    simp [U,ne]
  obtain ⟨_,hj,all⟩ := indexed_trace (β:=b) (q:=q) (ε:=delay N a) p.sub mt p.hn p.hd p.hu p.rank
    s U stay (fun n _ _ => p.profile n (by omega))
  have id : liftGraph U = G.deleteEdges {e | e ∈ L} := by rw [eq]; exact lift_delete p.sub R
  rw [id] at all
  exact fun _ h _ => enlarge_index (all _ h) (by omega)

end
end CoulombR12.ForestRules
