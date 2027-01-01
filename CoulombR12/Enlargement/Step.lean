import CoulombR3.Section2.ReduceSeed

/-! Both growth rules strictly increase the number of edges. The unrounded part of the size limit is integral. -/
open Set Function
open scoped BigOperators Classical Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.Enlargement
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Filter SimpleGraph Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A I J : G.Subgraph}
    {N η α b M : ℝ} {w : Sym2 V → ℝ} {g k : ℕ} {F : Finset (Sym2 V)}
set_option maxHeartbeats 1200000

lemma strictly_more (m : Move N η α b w g k J A) : J.edgeSet.ncard < A.edgeSet.ncard := by
  rcases m with ⟨u,_,v,h,miss,_,rfl⟩ | ⟨sub,_,inc,_⟩
  · rw [touch_edges29,Set.ncard_insert_of_notMem miss]
    exact Nat.lt_succ_self _
  have q := Set.ncard_le_ncard sub.1
  unfold d at inc
  omega

/-- Every allowed move strictly increases edge count in the same finite graph. -/
theorem termination (G : SimpleGraph V) (N η α b : ℝ) (w : Sym2 V → ℝ) (g k : ℕ) :
    WellFounded (fun A J : G.Subgraph => Move N η α b w g k J A) := by
  let count := fun H : G.Subgraph => G.edgeSet.ncard - H.edgeSet.ncard
  apply Subrelation.wf _ (measure count).wf
  intro A J m
  change G.edgeSet.ncard - A.edgeSet.ncard < G.edgeSet.ncard - J.edgeSet.ncard
  have x := strictly_more m
  have y : A.edgeSet.ncard ≤ G.edgeSet.ncard := Set.ncard_le_ncard A.edgeSet_subset
  omega

lemma limit_eq (g k : ℕ) (hp : 0 < η) :
    lim g k η = ⌈((g:ℝ)+4)*(k+2)+100/η⌉₊ := by
  have z : ((g:ℝ)+4)*(k+2) = (((g+4)*(k+2):ℕ):ℝ) := by push_cast; rfl
  rw [z,add_comm _ (100/η),Nat.ceil_add_natCast (by positivity),add_comm]
  rfl

lemma added (h : I ≤ A) :
    ∑ e ∈ edges A \ edges I, negContrib N w e = loss N w A - loss N w I := by
  rw [eq_sub_iff_add_eq]
  exact Finset.sum_sdiff (mono_edges h)

end
end CoulombR12.Enlargement
