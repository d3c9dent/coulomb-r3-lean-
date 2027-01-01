import CoulombR12.TwoLayout.Reading

/-! Actual labelled chord endpoints and the spanning tree, with the chosen order and both true times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoLayout
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TreeVolume Restoration
open Spread Anchor
open TwoChords
open TwoChords.Paper (Slots clocks realPhase deposit)
open TwoChords.Residence (thick)
open TwoFee
open TwoIntegral (History Scales Supported)
open CoulombR12.Tree (μ₀ μ₁)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
open TwoChords.CoreGraph
open TwoSheet
open TwoIntegral (Integrand rest mem_rest viewed allFree)
variable {n k : ℕ} {a σ E H d μ M Q R δ t ℓ : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {G B D : SimpleGraph V} {x y i j : V} {e : Sym2 V}
    {u : V → Fin n} {L : V → ℝ → PhasePoint}
    {p : I → RoughPin} {φ : Fin 2 → ℝ} {h : History F w A n μ}
    {b : Deck B I E} {Z : V → PhasePoint} {τ : Sym2 V → ℝ}

open Specification (Route Seat Core twig)
open VelocityTest (name code)
open TwoWeights (eligible Pick select)
variable {U : Full n} {r : Route w U}
    {p₀ : Seat r} {c : Pick r} {m : Mount r}

lemma localize (l : ↥(eligible r)) :
    ∃ v : r.J.verts × r.J.verts, loose r v ∧ side r v = l.val := by
  have q : l.val ∉ Set.range (label r.q) :=
    mt (FirstEquality.mem_retained r.q).mpr
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp l.property).1).2
  have a : l.val ∈ (r.J.map U.hom).edgeSet :=
    (Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp l.property).2
  obtain ⟨⟨i,j⟩,e⟩ := l.val.exists_rep
  change s(i,j) = l.val at e
  rw [←e] at q a
  have adj : (r.J.map U.hom).Adj i j := a
  obtain ⟨x,y,u,rfl,rfl⟩ := adj
  refine ⟨(⟨x,r.J.edge_vert u⟩,⟨y,r.J.edge_vert u.symm⟩),⟨u,?_⟩,e⟩
  exact fun f => q ⟨⟨s(x,y),f⟩,rfl⟩

def tips (l : ↥(eligible r)) := (localize l).choose

lemma link (l : ↥(eligible r)) : loose r (tips l) := (localize l).choose_spec.1

lemma code_link (l : ↥(eligible r)) : side r (tips l) = l.val :=
  (localize l).choose_spec.2

def arc (l : ↥(eligible r)) := s((tips l).1,(tips l).2)

def list (p₀ : Seat r) (c : Pick r) : Core r.q r.J ⊕ Fin 2 → Sym2 r.J.verts :=
  Sum.elim (actualLayout p₀).edge (fun j => arc (c j))

lemma list_inj (p₀ : Seat r) (c : Pick r) : Injective (list p₀ c) := by
  have u (i : Core r.q r.J) (j : Fin 2) : (actualLayout p₀).edge i ≠ arc (c j) := by
    intro t
    have f := name_local p₀ i
    rw [t] at f
    exact (link (c j)).out ⟨i.val,f.symm⟩
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (Subtype.ext (label_injective r.q
      ((name_local p₀ i).symm.trans ((congrArg (Sym2.map (code r)) e).trans (name_local p₀ j)))))
  · exact (u _ _ e).elim
  · exact (u _ _ e.symm).elim
  exact congrArg Sum.inr (c.injective (Subtype.ext ((code_link (c i)).symm.trans
    ((congrArg (Sym2.map (code r)) e).trans (code_link (c j))))))

lemma list_good (p₀ : Seat r) (c : Pick r) (i : Core r.q r.J ⊕ Fin 2) :
    list p₀ c i ∉ Sym2.diagSet := by
  cases i with
  | inl i => exact (twig r.q r.J).not_isDiag_of_mem_edgeSet ((actualLayout p₀).edge_mem i)
  | inr j => exact (link (c j)).1.ne

def graph (p₀ : Seat r) (c : Pick r) := fromEdgeSet (Set.range (list p₀ c))

def positions (p₀ : Seat r) (c : Pick r) : Slots (graph p₀ c) (Core r.q r.J ⊕ Fin 2) where
  edge := list p₀ c
  inj := list_inj p₀ c
  full := by
    ext e
    rw [SimpleGraph.mem_edgeFinset,graph,edgeSet_fromEdgeSet,Set.mem_sdiff,
      Set.mem_range,Finset.mem_image]
    constructor
    · rintro ⟨⟨i,rfl⟩,_⟩
      exact ⟨i,Finset.mem_univ _,rfl⟩
    rintro ⟨i,_,rfl⟩
    exact ⟨⟨i,rfl⟩,list_good p₀ c i⟩

lemma twice (p₀ : Seat r) (c : Pick r) : Twice (graph p₀ c) :=
  low_rank (actualLayout p₀) (positions p₀ c) (fun _ => rfl)

end
end CoulombR12.TwoLayout
