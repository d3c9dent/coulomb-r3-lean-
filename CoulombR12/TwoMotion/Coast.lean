import CoulombR12.TwoObserved.High
import CoulombR12.CycleShift.Tree
import CoulombR12.VelocityPath.Move
import CoulombR12.ShortFlow.Mixed

/-! Comparison phases along the actual layout, with the canonical uncut flow. -/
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

lemma same (F : FlowData a σ) (l : t ∈ Icc (-a) σ) (y : PhasePoint) :
    Lag.move (Monitor.clock F) F.field t y = CycleVisit.coast F t y := by
  have q : CycleLocal.extForce (0 : Returns.Force σ) = fun _ => 0 := by
    funext r
    rw [CycleLocal.extForce,indicator_apply]
    split <;> rfl
  rw [Lag.move_at (B:=Monitor.clock F) l,←ShortFlow.to_coast F l]
  unfold ShortFlow.phase CycleLocal.run
  generalize_proofs p u e v
  revert v
  rw [q]
  intro
  rfl

lemma orbit (F : FlowData a σ) (p₀ : Seat r)
    (y₀ : Config (Core r.q r.J)) (x : r.J.verts) (l : t ∈ Icc (-a) σ) :
    (allFree F r.J.verts).lines (TwoObserved.free F p₀ y₀) x t =
      CycleVisit.coast F t (TwoObserved.free F p₀ y₀ x) :=
  same F l _

lemma root (F : FlowData a σ) (p₀ : Seat r) (y₀ : Config (Core r.q r.J))
    (l : p₀.clock y₀.1 ∈ Icc (-a) σ) :
    CycleVisit.coast F (p₀.clock y₀.1) (TwoObserved.free F p₀ y₀ r.entry) = y₀.2 := by
  rw [←same F l,Lag.move_at (B:=Monitor.clock F) l]
  exact VelocityTest.root_eq (tree:=r.twigs) (o:=r.entry)
    (p:=(actualLayout p₀).pins y₀.1) (L:=F.field) (z:=y₀.2) (B:=Monitor.clock F) l

lemma along (F : FlowData a σ) (p₀ : Seat r) (y₀ : Config (Core r.q r.J))
    (i : Core r.q r.J) (l : clocks y₀.1 i ∈ Icc (-a) σ) :
    let y := ((actualLayout p₀).index i).val
    let h := far_pos r.twigs ((actualLayout p₀).index i).property
    let z := treeParent _ r.twigs r.entry y h
    let Z := TwoObserved.free F p₀ y₀
    CycleVisit.coast F (clocks y₀.1 i) (Z y) -
      CycleVisit.coast F (clocks y₀.1 i) (Z z) = (y₀.1 i).2 := by
  let g := actualLayout p₀
  have f := far_pos g.tree (g.index i).property
  have q := VelocityTest.child (tree:=g.tree) (B:=Monitor.clock F)
    (p:=g.pins y₀.1) (L:=F.field) (s:=g.epoch y₀.1) (z:=y₀.2) f (by rw [g.eq];exact l)
  rw [g.eq] at q
  dsimp only
  rw [←same F l,←same F l,Lag.move_at (B:=Monitor.clock F) l,Lag.move_at (B:=Monitor.clock F) l]
  exact sub_eq_of_eq_add' q

end
end CoulombR12.TwoMotion
