import CoulombR12.TwoLayout.Graph

/-! The high case drops precisely the fixed heavy slot and keeps both selected chords. -/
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

def lift (s : I) : (Others s ⊕ Fin 2) → I ⊕ Fin 2 :=
  Sum.map Subtype.val id

lemma injection (s : I) : Injective (lift s) := by
  rintro (x|x) (y|y) h <;> simp only [lift,Sum.map_inl,Sum.map_inr,id_eq] at h
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
  · contradiction
  · contradiction
  exact congrArg Sum.inr (Sum.inr.inj h)

lemma fixed (m : Mount r) (c : Pick r) (i : Core r.q r.J) :
    (positions (Seat.zero r) c).edge (.inl i) = m.layout.edge i := by rw [m.fixed];rfl

lemma middle (m : Mount r) (c : Pick r) :
    (positions (Seat.zero r) c).edge (.inl m.slot) = s(m.left,m.right) :=
  (fixed m c _).trans m.names

lemma adj (m : Mount r) (c : Pick r) :
    (graph (Seat.zero r) c).Adj m.left m.right := by
  have d := (positions (Seat.zero r) c).mem (.inl m.slot)
  rw [middle m c,SimpleGraph.mem_edgeFinset] at d
  exact d

def aside (m : Mount r) (c : Pick r) :
    Slots (CoreGraph.outside (graph (Seat.zero r) c) (TwoIntegral.rest m.left m.right))
      (Others m.slot ⊕ Fin 2) where
  edge := (positions (Seat.zero r) c).edge ∘ lift m.slot
  inj := (positions (Seat.zero r) c).inj.comp (injection m.slot)
  full := by
    let q := positions (Seat.zero r) c
    rw [erase (adj m c),←middle m c]
    ext e
    rw [Finset.mem_erase,Finset.mem_image]
    constructor
    · rintro ⟨l,t⟩
      obtain ⟨i,rfl⟩ := q.pick t
      cases i with
      | inl j =>
        have h : j ≠ m.slot := fun v => l (congrArg q.edge (congrArg Sum.inl v))
        exact ⟨.inl ⟨j,h⟩,Finset.mem_univ _,rfl⟩
      | inr j => exact ⟨.inr j,Finset.mem_univ _,rfl⟩
    rintro ⟨i,_,rfl⟩
    refine ⟨fun l => ?_,q.mem _⟩
    have k : lift m.slot i = .inl m.slot := q.inj l
    cases i with
    | inl i => exact i.property (Sum.inl.inj k)
    | inr i => simp [lift] at k

lemma aside_tree (m : Mount r) (c : Pick r) (i : Others m.slot) :
    (aside m c).edge (.inl i) = m.layout.edge i.val := fixed m c i.val

end
end CoulombR12.TwoLayout
