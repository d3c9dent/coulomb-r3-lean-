import CoulombR12.ScheduleDetails.Both

/-! Reduction of the actual stopped graph, including the maximum-weight assertion and the simultaneous metric cycle bounds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.ScheduleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph Sync Reduction Reduction.Blocks
open MaximalForest
set_option synthInstance.maxSize 8192
variable {V : Type} [Fintype V] {D M G U : SimpleGraph V}
  {w v : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ} {N : ℝ} {a b γ : ℕ → ℝ}
  {B T : Finset (Live D M)} {i j : ℕ} {o : Option M.ConnectedComponent}
  {z : M.ConnectedComponent → V} {S K : Finset (Live D M)}
  {L : List (Sym2 V)} {Q : List (M.ConnectedComponent × Live D M)}
attribute [local instance high] bindEq

open ForestRules
variable {g k : ℕ} {α b₀ b₁ δ : ℝ} {tag : Sym2 V → Prop}
attribute [local irreducible] Sync.size
set_option maxRecDepth 4096

open CoulombR3.Section1
open Passages Marks Graph
open CoulombR3.Section3 CoulombR3.Section2.Particles
variable {n m : ℕ} {P : GroupSystem n}

def Result (B : VlasovBackground) (u : Settings) (f : Sym2 (Fin n) → LocalEdge P)
    (X : ConnStampedSubgraph (⊤ : SimpleGraph (Fin n)) (Fin m))
    (D : SimpleGraph X.1.sub.verts) (g k : ℕ) (a b : ℕ → ℝ) (α b₀ b₁ : ℝ) :=
  let w := sums B u f P.t₁
  let G := X.1.sub.coe
  let W := w ∘ embedEdge X.1.sub
  let Q := (Moments.clock B u ∘ f) ∘ embedEdge X.1.sub
  let mark := flag B u f X.1.sub
  Matching D ∧ OrdinaryForest G D W Q mark P.N b₁ a b g ∧
  ∀ (I : Full n) (J : G.Subgraph) (η : ℝ), η < inflation B u.ψ →
    Ended P.N η α b₀ w g k I (J.map X.1.sub.hom) →
    (∀ e ∈ cyclicEdgesOutside (J.map X.1.sub.hom) X, P.N^(-(4*α)) ≤ w e) →
    ∀ (o : J.verts) (cut : Option (Sym2 J.verts)),
    (∀ e, cut = some e → e ∈ cyclic J.coe ∧ ¬mark (embedEdge J e)) →
    WithSeed G J o D W (low P.N a) (high P.N b) a Q P.N g cut mark b₁

theorem proposition_reduce (B : VlasovBackground) (u : Settings) (table : Table g k a b α b₀ b₁)
    (hd : 0 < δ) (hu : δ < 1/10) (cap : b₁ < inflation B u.ψ)
    (room : 0 ≤ min u.κ (10*u.a)) :
    ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n}, P.N = n →
    ∀ (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (Λ : Finset ℝ),
    Before B P u.Tbar u.A u.ψ u.ε Λ → Pruning.IsSingle B u P →
    Stop.Trees (sums B u (labels hn hc) P.t₁) k (P.N^(1+δ)) →
    Safe B u (labels hn hc) a b g →
    ∀ {m : ℕ} (X : ConnStampedSubgraph (⊤ : SimpleGraph (Fin n)) (Fin m)),
    stampedRank (flags B u.ψ (labels hn hc)) X.1 < g →
    ∀ D : SimpleGraph X.1.sub.verts, D ≤ X.1.sub.coe →
    (∀ e ∈ D.edgeSet, flag B u (labels hn hc) X.1.sub e) →
    Result B u (labels hn hc) X D g k a b α b₀ b₁ := by
  filter_upwards [ForestRules.proposition_reduce (B:=B) (u:=u) table hd hu cap room]
    with n obtain_all P eq hn hc Λ before lone trees safe m X rank D s z
  have ms (f) := CycleTimes.mono (show Graph.Setup P from ⟨before.h0,before.three⟩) B u f
  obtain ⟨matchD,base,each⟩ := obtain_all eq hn hc Λ before lone trees safe X rank D s z
  refine ⟨matchD,unrooted (fun _ => ms _) base,?_⟩
  intro I J η e done present origin cut pr
  exact seeded (fun _ => ms _) (each I J η e done present origin cut pr)

end
end CoulombR12.ScheduleDetails
