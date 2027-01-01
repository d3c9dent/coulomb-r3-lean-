import CoulombR12.TwoObserved.Data

/-! The full history generates the tests from the physical observations and the comparison accuracy. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoObserved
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
variable {n k : ℕ} {a σ H d μ M Q R δ t ℓ Y : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ}
    {U : Full n} {r : Route w U} {c : Pick r} {g : Mount r}
    {I : Type} [Fintype I] {B : SimpleGraph r.J.verts}
    {b : Deck B I (TwoFee.gate F w H)}
    {p : I → RoughPin} {φ : Fin 2 → ℝ} {z : TwoWeights.omitted r → ℝ}
    {L : r.J.verts → ℝ → PhasePoint} {v : TreeVolume.Times r.q}
    {Z : r.J.verts → PhasePoint} {τ : Sym2 r.J.verts → ℝ}

variable {t₀ : Pins.Times n} {Y₀ : ShortRank.Scene (Monitor.clock F) r.J.verts}

/-- A fixed choice of the two spatial cutoffs on the two chords and the
enlargement exactly on restored bridges. The common short cover is
chosen later on the support, in `TwoCover`. -/
structure Fixed (b : Deck B I (TwoFee.gate F w H)) (n : ℕ) (μ d : ℝ) : Prop where
  paid : b.priced n μ d
  full : ∀ i, b.b.tag (b.s.edge i) = Set.univ

lemma Data.witness (q : Data h r b t₀ p) (src : Source h r cal d M)
    (ticket : Fixed b n μ Y) (sub : B ≤ r.J.coe)
    (host : h.G = Seeds.graphOf r)
    (off : ∀ i, some (actual h r b.s i) ≠ h.o)
    (timed : ∀ i, date r b.s t₀ i = Sum.elim (clocks p) φ i)
    (near : follows h r H Y₀ Z)
    (move : ∀ i, Signed (p i).2 (Y₀.lines Z (b.x (.inl i)) (clocks p i) -
      Y₀.lines Z (b.y (.inl i)) (clocks p i))) :
    TwoSheet.Witness h b Y (code r) (Y₀.lines Z) p φ (actual h r b.s) := by
  refine ⟨ticket.paid,coded h host,Spread.inject r.J,admissible near,
    name_at sub,fun i => q.original sub i (timed i) host (off i),
    fun i => by rw [ticket.full];exact Set.mem_univ _,
    fun i => floor (b:=b) src sub (.inr i),move,?_⟩
  intro i f
  have m := q.plain i f
  unfold phase at m
  rw [timed] at m
  exact m

lemma actual_chords (s : Slots B (I ⊕ Fin 2)) (c : Pick r)
    (eq : ∀ i, s.edge (.inr i) = TwoLayout.arc (c i)) (i : Fin 2) :
    actual h r s (.inr i) = TwoWeights.edge h r (select c i) := by
  rw [actual,eq,atEdge]
  exact congrArg (labels h.hn h.hc) (TwoLayout.code_link _)

lemma Data.tree_date (q : Data h r b t₀ p) (sub : B ≤ r.J.coe)
    (timed : ∀ i, date r b.s t₀ i = Sum.elim (clocks p) φ i) (i : I) :
    clocks p i ∈ Kick.span (Monitor.clock F) := by
  have m := q.valid sub (.inl i)
  rw [timed] at m
  exact ⟨m.1,m.2.trans h.tr.first.mem.2⟩

end
end CoulombR12.TwoObserved
