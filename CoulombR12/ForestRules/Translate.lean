import CoulombR12.ForestRules.Phase

/-! The marked matching may be any chosen subset, independently of the angular slots used later. The clock on a mark is uniform. -/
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

open Passages Marks Graph
open CoulombR3.Section3 CoulombR3.Section2.Particles
variable {n m : ℕ} {B : VlasovBackground} {P : GroupSystem n} {u : Settings} {Λ : Finset ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {X : ConnStampedSubgraph (⊤ : SimpleGraph (Fin n)) (Fin m)}
    {D : SimpleGraph X.1.sub.verts}

def flag (B : VlasovBackground) (u : Settings) (f : Sym2 (Fin n) → LocalEdge P)
    (H : Full n) (e : Sym2 H.verts) := marked B u.ψ (f (embedEdge H e))

def Safe (B : VlasovBackground) (u : Settings) (f : Sym2 (Fin n) → LocalEdge P)
    (a b : ℕ → ℝ) (g : ℕ) :=
  ∀ j < 2*g, ¬ Sync.Test (· < ·) ⊤ (Moments.clock B u ∘ f) (sums B u f P.t₁)
    (size g (b j)) (low P.N a j) (high P.N b j) (delay P.N a j)

theorem translate (table : Table g k a b α b₀ b₁)
    (hd : 0 < δ) (hu : δ < 1/10) (cap : b₁ < inflation B u.ψ)
    (before : Before B P u.Tbar u.A u.ψ u.ε Λ) (room : 0 ≤ min u.κ (10*u.a))
    (lone : Pruning.IsSingle B u P)
    (trees : Stop.Trees (sums B u (labels hn hc) P.t₁) k (P.N^(1+δ)))
    (safe : Safe B u (labels hn hc) a b g)
    (time : ∀ i < 2*g, delay P.N a i < B.T/2)
    (rank : stampedRank (flags B u.ψ (labels hn hc)) X.1 < g)
    (sub : D ≤ X.1.sub.coe)
    (pair : ∀ e ∈ D.edgeSet, flag B u (labels hn hc) X.1.sub e) :
    Data X.1.sub.coe D (sums B u (labels hn hc) P.t₁ ∘ embedEdge X.1.sub)
      ((Moments.clock B u ∘ labels hn hc) ∘ embedEdge X.1.sub)
      (flag B u (labels hn hc) X.1.sub) P.N B.T δ g k a b α b₀ b₁ := by
  have h : Graph.Setup P := ⟨before.h0,before.three⟩
  have np : 1 < P.N := by linarith [h.n₃]
  have rk := Pruning.small_rank X _ rank
  refine ⟨np,hd,hu,rk,table,sub,pair,?_,?_,?_,?_,time,?_⟩
  · intro i j m k a ne
    have ij : i.val ≠ j.val := fun eq => m.ne (Subtype.ext eq)
    have jk : j.val ≠ k.val := fun eq => a.ne (Subtype.ext eq)
    have adj := shared hn hc ij jk (fun eq => ne (embed_inj X.1.sub eq))
    have tag : marked B u.ψ (labels hn hc s(i.val,j.val)) := pair s(i,j) m
    exact (Pruning.peak_upper h before room lone tag adj).trans_lt
      ((Real.rpow_lt_rpow_of_exponent_lt np (Pruning.factor_lower B u)).trans_le
        (Pruning.peak_lower h tag))
  · intro e he
    exact (Real.rpow_lt_rpow_of_exponent_lt np cap).trans_le (Pruning.peak_lower h he)
  · intro e he
    unfold flag at he
    simp only [Function.comp_apply,Moments.clock,he,↓reduceIte]
    linarith
  · intro i
    exact CycleTimes.mono h B u _
  intro i hi
  have lim := (table.fits ((Nat.zero_le _).trans_lt rk)).2 i hi
  apply pull_scale (G:=⊤) (w:=sums B u (labels hn hc) P.t₁)
    (q:=Moments.clock B u ∘ labels hn hc) _ X.1.sub
  exact ⟨fun J c t sy => trees J c t (sy.trans lim),safe i hi⟩

end
end CoulombR12.ForestRules
