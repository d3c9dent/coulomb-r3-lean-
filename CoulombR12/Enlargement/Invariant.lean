import CoulombR12.Enlargement.Step

/-! All legal prefixes of the enlargement stay inside the budget, independently of the order of moves. -/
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

section Steps
variable (hn : 1 < N) (ha : 0 < α) (hb : 0 < b) (ht : 0 < η)
    (small : α < 1/10^7*((g:ℝ)+1)^(-4:ℤ))
    (stop : Stops F G N w g (lim g k η)) (seed : Seed N w k I)

include hn ha hb ht small stop seed

theorem invariant (path : Relation.ReflTransGen (Move N η α b w g k) I A) :
    ∃ T E r, State N η α w g k I A T E r ∧ r ≤ g ∧ E.card ≤ ⌈100/η⌉₊ := by
  obtain ⟨ci,pi,si,neg⟩ := seed
  induction path with
  | refl =>
    obtain ⟨x,hx⟩ := ci.nonempty
    obtain ⟨D,_,di,dv,dt⟩ := extend (inferInstance : Finite V) ci (singleton_tree x) (by simpa using hx)
    refine ⟨D,∅,0,⟨le_rfl,ci,pi,dt,dv,di,by simp,by simp,by omega,?_,?_⟩,by omega,by simp⟩
    · simpa using si
    · simp
  | @tail J A _ step ih =>
    obtain ⟨T,E,r,s,rr,ee⟩ := ih
    obtain ⟨sz,cost,_⟩ := size_cost s ha small neg rr ee
    obtain ⟨rank,heavy⟩ := stop J s.con s.pos sz cost
    obtain ⟨_,T',E',r',s',e',rle⟩ := advance hn ha hb ht s step
    have dr : r < g := by
      have z := s.count
      unfold d at z
      unfold seedRank29 at rank
      rw [Nat.card_coe_set_eq] at rank
      omega
    have el : E.card < ⌈100/η⌉₊ := by
      have z := (lt_div_iff₀ ht).mpr (heavy T s.inside s.tree E s.kept η s.heavy)
      exact_mod_cast z.trans_le (Nat.le_ceil (100/η))
    exact ⟨T',E',r',s',by omega,by omega⟩

/-- All bounds hold even before the procedure stops. In particular the loss
sum is over just the newly inserted edges. -/
theorem bounds (hm : 1 ≤ M) (path : Relation.ReflTransGen (Move N η α b w g k) I A) :
    I ≤ A ∧ A.Connected ∧ A.edgeSet.ncard ≤ ⌈((g:ℝ)+4)*(k+2)+100/η⌉₊ ∧
    seedRank29 F A < g ∧ N^(-(2:ℝ)) ≤ capFactor M w A * ∏ e ∈ edges A, w e ∧
    (∑ e ∈ edges A \ edges I, negContrib N w e) ≤ 400*((g:ℝ)+1)^3*α := by
  obtain ⟨T,E,r,s,rr,ee⟩ := invariant hn ha hb ht small stop seed path
  obtain ⟨sz,cost,inc⟩ := size_cost s ha small seed.2.2.2 rr ee
  have rank := (stop A s.con s.pos sz cost).1
  rw [←limit_eq _ _ ht,added s.sub]
  exact ⟨s.sub,s.con,sz,rank,
    (Real.rpow_le_rpow_of_exponent_le hn.le (show -(2:ℝ) ≤ -loss N w A by linarith)).trans
      (capFactor_mul_prod_ge_negContrib hm hn w A s.pos),by linarith⟩

end Steps

end
end CoulombR12.Enlargement
