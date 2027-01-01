import CoulombR12.TwoLayout.Basis

/-! The uncontracted extension uses the actual assigned date of the heavy edge. -/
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

lemma times_aside (m : Mount r) (c : Pick r) (z : TwoWeights.omitted r → ℝ)
    (t : TreeVolume.Times r.q) {p : Others m.slot → RoughPin}
    (e : ∀ i, clocks p i = t i.val.val) (j : Others m.slot ⊕ Fin 2) :
    localTime r (Specification.stitch r.q (t,z)) ((aside m c).edge j) =
      Sum.elim (clocks p) (chosen c z) j := by
  cases j with
  | inl i =>
    change localTime r _ ((actualLayout (Seat.zero r)).edge i.val) = clocks p i
    rw [localTime,comp_apply,name_local,e]
    exact congrFun (Specification.project_stitch r.q t z) i.val.val
  | inr i =>
    change Specification.stitch r.q (t,z) (side r (tips (c i))) = z (select c i)
    rw [code_link,Specification.stitch,dite_eq_right
      (show (c i).val ∉ Set.range (label r.q) from (select c i).property)]
    rfl

lemma Local.high {z : TwoWeights.omitted r → ℝ} {t : TreeVolume.Times r.q}
    (l : Local F c (Specification.stitch r.q (t,z)))
    (m : Mount r) {p : Others m.slot → RoughPin}
    (e : ∀ i, clocks p i = t i.val.val) :
    TwoCover.Small F (graph (Seat.zero r) c)
      (CoreGraph.outside (graph (Seat.zero r) c) (TwoIntegral.rest m.left m.right))
      ((aside m c).allTimes (clocks p) (chosen c z)) := by
  apply l.common
  intro j a
  obtain ⟨i,rfl⟩ := (aside m c).pick a
  rw [times_aside m c z t e]
  exact (aside m c).fill_edge ..

lemma anchor_time (m : Mount r) (z : TwoWeights.omitted r → ℝ) (t : TreeVolume.Times r.q) :
    localTime r (Specification.stitch r.q (t,z)) s(m.left,m.right) = t m.slot.val := by
  rw [←m.names,m.fixed,localTime,comp_apply,name_local]
  exact congrFun (Specification.project_stitch r.q t z) m.slot.val

end
end CoulombR12.TwoLayout
