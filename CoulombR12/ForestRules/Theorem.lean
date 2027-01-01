import CoulombR12.ForestRules.Translate

/-! Both versions of the forest reduction for actual stopped weights, arbitrary ordered thresholds and any chosen subset of the matching. -/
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

def Conclusion (B : VlasovBackground) (u : Settings) (f : Sym2 (Fin n) → LocalEdge P)
    (X : ConnStampedSubgraph (⊤ : SimpleGraph (Fin n)) (Fin m))
    (D : SimpleGraph X.1.sub.verts) (g k : ℕ) (a b : ℕ → ℝ) (α b₀ b₁ : ℝ) :=
  let w := sums B u f P.t₁
  let G := X.1.sub.coe
  let W := w ∘ embedEdge X.1.sub
  let Q := (Moments.clock B u ∘ f) ∘ embedEdge X.1.sub
  let mark := flag B u f X.1.sub
  Matching D ∧ Plain G D W Q mark P.N b₁ a b g ∧
  ∀ (I : Full n) (J : G.Subgraph) (η : ℝ), η < inflation B u.ψ →
    Ended P.N η α b₀ w g k I (J.map X.1.sub.hom) →
    (∀ e ∈ cyclicEdgesOutside (J.map X.1.sub.hom) X, P.N^(-(4*α)) ≤ w e) →
    ∀ (o : J.verts) (cut : Option (Sym2 J.verts)),
    (∀ e, cut = some e → e ∈ cyclic J.coe ∧ ¬mark (embedEdge J e)) →
    Specified G J o D W (low P.N a) (high P.N b) a Q P.N g cut mark b₁

/-- Proposition p:reduce. The active rows are drawn from the ordered test
list, with b₁ the maximum exponent. All paired marks are preserved, as are
unpaired marks. The only exemption from the heavy-edge assertion is the
prescribed unmarked cyclic edge. -/
theorem proposition_reduce (table : Table g k a b α b₀ b₁)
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
    Conclusion B u (labels hn hc) X D g k a b α b₀ b₁ := by
  filter_upwards [table.small_time B.hT] with n time P eq hn hc Λ before lone trees safe m X rank D s z
  rw [←eq] at time
  have p := translate table hd hu cap before room lone trees safe time rank s z
  have c : X.1.sub.coe.Connected := (show X.1.sub.Connected from X.2).coe
  refine ⟨peak_matching s p.dominant,p.plain c,?_⟩
  intro I J η e done present o cut pr
  have v := table.rows 0 (by have := p.pos; omega)
  have h : Graph.Setup P := ⟨before.h0,before.three⟩
  exact p.specified c (transfer_seed J (v.1.trans v.2.1) done) (transfer_present X J present)
    (fun i hi => (Real.rpow_lt_rpow_of_exponent_lt p.hn e).trans_le
      (Pruning.peak_lower h (z i hi))) o cut pr

end
end CoulombR12.ForestRules
