import CoulombR12.Pruning.Reduce
import CoulombR12.CycleTimes.Theorem

/-! Reduction for an arbitrary ordered list of tests and an arbitrary subset of the marks. -/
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

def low (N : ℝ) (a : ℕ → ℝ) (i : ℕ) := N^(-a i)
def high (N : ℝ) (b : ℕ → ℝ) (i : ℕ) := N^(b i)
def delay (N : ℝ) (a : ℕ → ℝ) (i : ℕ) := N^(-(2*a i))

/-- Only the first 2g slots of the ordered list can be used. -/
structure Table (g k : ℕ) (a b : ℕ → ℝ) (α b₀ b₁ : ℝ) : Prop where
  rows : ∀ i < 2*g, 0 < a i ∧ a i < α ∧ b₀ ≤ b i ∧ 0 < b i ∧ b i ≤ b₁ ∧ size g (b i) ≤ k
  small : b₁ < 1

namespace Table
variable (x : Table g k a b α b₀ b₁)
include x

theorem fits (h : 0 < g) : 8 ≤ k ∧ ∀ i < 2*g, ⌈2/b i⌉₊+1 ≤ k := by
  suffices y : ∀ i < 2*g, 8 ≤ k ∧ ⌈2/b i⌉₊+1 ≤ k from
    ⟨(y 0 (by omega)).1,fun i l => (y i l).2⟩
  intro i hi
  obtain ⟨_,_,_,bp,bl,sz⟩ := x.rows i hi
  have bu := bl.trans_lt x.small
  have t : (1:ℝ) ≤ ((g:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) g]
  have z : 2/b i + 8 ≤ 10^4*((g:ℝ)+1)^2/b i := by
    apply (le_div_iff₀ bp).mpr
    rw [add_mul,div_mul_cancel₀ _ bp.ne']; linarith
  have r : 2/b i + 8 ≤ (size g (b i) : ℝ) := by
    unfold size; exact z.trans (Nat.le_ceil _)
  have u : (8:ℝ) ≤ (size g (b i) : ℝ) := by linarith [show 0 < 2/b i by positivity]
  have v : (⌈2/b i⌉₊ : ℝ) + 1 ≤ (size g (b i) : ℝ) :=
    by linarith [Nat.ceil_lt_add_one (show 0 ≤ 2/b i by positivity)]
  exact ⟨(show 8 ≤ size g (b i) by exact_mod_cast u).trans sz,
    (show ⌈2/b i⌉₊+1 ≤ size g (b i) by exact_mod_cast v).trans sz⟩

theorem small_time (ht : 0 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ i < 2*g, delay n a i < T/2 := by
  suffices h : ∀ᶠ x : ℝ in atTop, ∀ i ∈ Finset.range (2*g), delay x a i < T/2 by
    simpa only [Finset.mem_range] using (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h
  apply (eventually_all_finset _).mpr
  exact fun i m =>
    (tendsto_rpow_neg_atTop (show 0 < 2*a i by
      exact mul_pos (by norm_num) (x.rows i (Finset.mem_range.mp m)).1)).eventually
        (gt_mem_nhds (half_pos ht))

end Table

structure Data (G M : SimpleGraph V) (w : Sym2 V → ℝ) (q : Sym2 V → ℝ → ℝ)
    (tag : Sym2 V → Prop) (N T δ : ℝ) (g k : ℕ) (a b : ℕ → ℝ) (α b₀ b₁ : ℝ) : Prop where
  hn : 1 < N
  hd : 0 < δ
  hu : δ < 1/10
  rank : graphNullity G < g
  table : Table g k a b α b₀ b₁
  sub : M ≤ G
  paired : ∀ e ∈ M.edgeSet, tag e
  dominant : Peak G M w
  mass : ∀ e, tag e → N^b₁ < w e
  width : ∀ e, tag e → T/2 ≤ q e (3/4) - q e (1/4)
  monotone : ∀ e, Monotone (q e)
  time : ∀ i < 2*g, delay N a i < T/2
  inputs : ∀ i < 2*g, ScaleData G w q g N δ (b i) (low N a i) (high N b i) (delay N a i)

end
end CoulombR12.ForestRules
