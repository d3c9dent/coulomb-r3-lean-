import CoulombR12.TwoWeights.Raw

/-! The tested graph has rank two, including the omitted pair slot before contraction. -/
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

lemma slots (s₀ : Slots B I) : B.edgeFinset.card = Fintype.card I := by
  rw [s₀.full,Finset.card_image_of_injective _ s₀.inj,Finset.card_univ]

lemma span (g : Layout D I) (l : ∀ j, g.edge j ∈ G.edgeSet) : D ≤ G := by
  intro x y b
  obtain ⟨t,m⟩ := (g.index.trans (lane g.tree g.root g.root)).surjective
    ⟨s(x,y),show s(x,y) ∈ D.edgeSet by simpa using b⟩
  have d : g.edge t = s(x,y) := congrArg (fun v : D.edgeSet => v.val) m
  simpa only [d,mem_edgeSet] using l t

lemma cardinal (g : Layout D I) : Fintype.card I + 1 = Fintype.card V := by
  rw [Fintype.card_congr g.index]
  have z := Fintype.card_subtype_compl (fun i => i = g.root)
  simp only [Fintype.card_subtype_eq] at z
  have a := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨g.root⟩)
  exact (congrArg (· + 1) z).trans (Nat.sub_add_cancel a)

lemma low_rank (g : Layout D I) (q : Slots G (I ⊕ Fin 2))
    (f : ∀ i, q.edge (.inl i) = g.edge i) : Twice G := by
  constructor
  · apply g.tree.connected.mono
    apply span g
    intro i
    rw [←f]
    exact mem_edgeFinset.mp (q.mem _)
  rw [slots q,Fintype.card_sum,Fintype.card_fin,←cardinal g]

lemma erase (a : G.Adj i j) :
    (outside G (rest i j)).edgeFinset = G.edgeFinset.erase s(i,j) := by
  ext e
  obtain ⟨⟨x,y⟩,rfl⟩ := e.exists_rep
  rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,Finset.mem_erase,
    SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
  change (G.Adj x y ∧ (x ∈ TwoIntegral.rest i j ∨ y ∈ TwoIntegral.rest i j)) ↔ _
  simp only [mem_rest,Ne,Sym2.eq_iff]
  have u := a.ne
  constructor
  · rintro ⟨h,v⟩
    exact ⟨by tauto,h⟩
  rintro ⟨k,l⟩
  have n := l.ne
  exact ⟨l,by grind⟩

lemma high_le (g : Frame D I) (a : G.Adj g.left g.right)
    (q : Slots (outside G (rest g.left g.right)) (Others g.slot ⊕ Fin 2))
    (f : ∀ i, q.edge (.inl i) = g.layout.edge i.val) : D ≤ G := by
  apply span g.layout
  intro i
  by_cases m : i = g.slot
  · rw [m,g.names];exact a
  rw [←f ⟨i,m⟩]
  exact mem_edgeFinset.mp (Finset.mem_of_mem_erase
    (by rw [←erase a];exact q.mem _))

lemma high_rank (g : Frame D I) (a : G.Adj g.left g.right)
    (q : Slots (outside G (rest g.left g.right)) (Others g.slot ⊕ Fin 2))
    (f : ∀ i, q.edge (.inl i) = g.layout.edge i.val) : Twice G := by
  refine ⟨g.layout.tree.connected.mono (high_le g a q f),?_⟩
  have b := slots q
  have c := Fintype.card_subtype_compl (fun i => i = g.slot)
  rw [erase a,Finset.card_erase_of_mem (by simpa using a : s(g.left,g.right) ∈ G.edgeFinset),
    Fintype.card_sum,Fintype.card_fin] at b
  unfold Anchor.Others at b
  rw [c] at b
  simp only [Fintype.card_subtype_eq] at b
  have kp := cardinal g.layout
  have ip := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨g.slot⟩)
  omega

end
end CoulombR12.TwoLayout
