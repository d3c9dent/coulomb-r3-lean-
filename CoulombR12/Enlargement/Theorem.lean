import CoulombR12.Enlargement.Invariant

/-! From rank control to well-founded enlargement and the full estimates, uniformly over legal choices. -/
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

def Grows (F : Finset (Sym2 V)) (N M η α b : ℝ) (w : Sym2 V → ℝ)
    (g k : ℕ) (I : G.Subgraph) :=
  WellFounded (fun A J : G.Subgraph => Move N η α b w g k J A) ∧
  (∃ A, Ended N η α b w g k I A) ∧
  ∀ A, Relation.ReflTransGen (Move N η α b w g k) I A →
    I ≤ A ∧ A.Connected ∧ A.edgeSet.ncard ≤ ⌈((g:ℝ)+4)*(k+2)+100/η⌉₊ ∧
    seedRank29 F A < g ∧ N^(-(2:ℝ)) ≤ capFactor M w A * ∏ e ∈ edges A, w e ∧
    (∑ e ∈ edges A \ edges I, negContrib N w e) ≤ 400*((g:ℝ)+1)^3*α

/-- Lemma l:grow, for every possible sequence of the two moves.
The prescribed seed may come from any of the stopping tests. -/
theorem lemma_grow {K : ℕ} (hk : 10 ≤ K) {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/10)
    (k : ℕ) {η b α : ℝ} (ht : 0 < η) (hb : 0 < b) (ha : 0 < α) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let R := firstRank (K:=K) (by omega) δ (-64)
    α < 1/10^7*((g:ℝ)+1)^(-4:ℤ) →
    ∀ᶠ B : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
    ∀ {V : Type} [Fintype V] {G : SimpleGraph V} (F : Finset (Sym2 V)) {M : ℝ}, 1 ≤ M →
    ∀ w : Sym2 V → ℝ, (∀ e, 0 ≤ w e) → ∀ {m : ℕ} (wl : Sym2 V → Fin m → ℝ),
    (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
    (∀ j ≤ R, rankSum F (weightP (G:=G) M c B (Real.log N) w wl) j ≤ N ^ rankThreshold K δ j) →
    ∀ I : G.Subgraph, Seed N w k I → Grows F N M η α b w g k I := by
  intro g R small
  obtain ⟨δ',l,r⟩ := exists_between hu
  filter_upwards [stops_of_control hk hd l r (lim g k η)] with B h
  intro c hc
  filter_upwards [h c hc,eventually_gt_atTop (1:ℝ)] with N st hn
  intro V _ G F M hm w hw m wl hp hs ctrl I seed
  have z := st F hm w hw wl hp hs ctrl
  obtain ⟨A,ended,_⟩ := lemma_2_11_grow hn hm ha hb ht small z seed.1 seed.2.1 seed.2.2.1 seed.2.2.2
  exact ⟨termination ..,⟨A,ended⟩,fun _ path => bounds hn ha hb ht small z seed hm path⟩

end
end CoulombR12.Enlargement
