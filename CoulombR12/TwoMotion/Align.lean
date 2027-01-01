import CoulombR12.TwoMotion.Follow

/-! Time alignment of the unanchored pins in the retained spanning tree. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoMotion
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
open Specification (Route Seat Core twig)
open VelocityTest (name code)
open TwoWeights (eligible Pick select Source)
open TwoLayout (cycle positions aside graph tips chosen)
open TwoIntegral (History)
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
open CycleShift (amp amp_ge sep Follows Aligned Tame)
open TwoObserved (Data follows)
open VelocityTest (radExp)
variable {n k : ℕ} {a σ H d μ M Q R δ t ℓ Y : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ₀}
    {U : Full n} {r : Route w U} {c : Pick r} {p₀ : Seat r}
    {b : Deck (graph p₀ c) (Core r.q r.J) (TwoFee.gate F w H)}
    {p : Core r.q r.J → RoughPin} {z : TwoWeights.omitted r → ℝ}
    {v : TreeVolume.Times r.q} {y₀ : Config (Core r.q r.J)}
    {Z : r.J.verts → PhasePoint} {t₀ : Pins.Times n}

/-- The pin conditions before the free change of variables. -/
structure Pinned (h : History F w A n μ₀) (p₀ : Seat r) (y₀ : Config (Core r.q r.J))
    (d : ℝ) : Prop where
  top : p₀.clock y₀.1 ∈ Icc (-a) h.P.t₁
  top_near : ‖y₀.2-actual h.P (code r r.entry) (p₀.clock y₀.1)‖ ≤ 2*boxScaleP0 n d
  time : ∀ i, clocks y₀.1 i ∈ Icc (-a) h.P.t₁
  near : ∀ i : Core r.q r.J,
    let y := ((actualLayout p₀).index i).val
    let hy := far_pos r.twigs ((actualLayout p₀).index i).property
    let z := treeParent _ r.twigs r.entry y hy
    let t := clocks y₀.1 i
    ‖(y₀.1 i).2 - (actual h.P (code r y) t - actual h.P (code r z) t)‖ ≤ 2*boxScaleP0 n d

lemma Pinned.align (p : Pinned h p₀ y₀ d) :
    Aligned F h.P (code r) (TwoObserved.free F p₀ y₀) r.twigs r.entry (2*boxScaleP0 n d) := by
  have g := h.tr.first.mem.2
  refine ⟨⟨_,p.top,?_⟩,?_⟩
  · rw [CycleShift.sep,root F p₀ y₀ ⟨p.top.1,p.top.2.trans g⟩]
    exact p.top_near
  intro y hy
  have ne : y ≠ r.entry := by
    rintro rfl
    simp at hy
  obtain ⟨i,e⟩ := (actualLayout p₀).index.surjective ⟨y,ne⟩
  have he : ((actualLayout p₀).index i).val = y := congrArg Subtype.val e
  subst y
  refine ⟨_,p.time i,?_⟩
  dsimp only
  rw [CycleShift.sep,CycleShift.sep,sub_sub_sub_comm,along F p₀ y₀ i ⟨(p.time i).1,(p.time i).2.trans g⟩]
  exact p.near i

end
end CoulombR12.TwoMotion
