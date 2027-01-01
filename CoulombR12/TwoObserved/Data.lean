import CoulombR12.TwoObserved.Labels

/-! Physical readings on all retained edges with one complete vector of clocks. -/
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

variable {t₀ : Pins.Times n}

def date (r : Route w U) {B : SimpleGraph r.J.verts}
    (s : Slots B (I ⊕ Fin 2)) (t₀ : Pins.Times n) (i : I ⊕ Fin 2) :=
  localTime r t₀ (s.edge i)

def phase (h : History F w A n μ) (r : Route w U) {B : SimpleGraph r.J.verts}
    (s : Slots B (I ⊕ Fin 2)) (t₀ : Pins.Times n) (i : I ⊕ Fin 2) :=
  let e := actual h r s i
  realPhase h.P e.left e.right (date r s t₀ i)

/-- Scale and time data restricted before taking any projections. -/
structure Data (h : History F w A n μ) (r : Route w U) {B : SimpleGraph r.J.verts}
    (b : Deck B I (TwoFee.gate F w H)) (t₀ : Pins.Times n) (p : I → RoughPin) : Prop where
  dates : ∀ e ∈ (Seeds.graphOf r).edgeSet, t₀ e ∈ Icc (-a) h.P.t₁
  bins : ∀ i, Bin n (phase h r b.s t₀ i) (b.raw i) (b.q i)
  plain : ∀ i, b.restored i = false →
    Signed (p i).2 (castPin (date r b.s t₀ (.inl i)) (phase h r b.s t₀ (.inl i)))

def follows (h : History F w A n μ) (r : Route w U)
    (H : ℝ) (Y : ShortRank.Scene (Monitor.clock F) r.J.verts) (Z : r.J.verts → PhasePoint) :=
  ∀ x, PairKernel.Close a h.P (code r x) (Y.lines Z x) (H*thick μ n)

lemma admissible {Y : ShortRank.Scene (Monitor.clock F) r.J.verts}
    (m : follows h r H Y Z) (x : r.J.verts) :
    PairKernel.Admit a h.P H μ (code r x) (Y.lines Z x) := by
  refine ⟨(Y.cont x (Z x)).mono (fun t v => ⟨v.1,v.2.trans h.tr.first.mem.2⟩),?_⟩
  rw [h.count]
  exact m x

namespace Data
variable (q : Data h r b t₀ p)
include q

lemma valid (sub : B ≤ r.J.coe) (i : I ⊕ Fin 2) :
    date r b.s t₀ i ∈ Icc (-a) h.P.t₁ :=
  q.dates _ (mapped (SimpleGraph.edgeSet_mono sub (SimpleGraph.mem_edgeFinset.mp (b.s.mem i))))

lemma original (sub : B ≤ r.J.coe) (i : I ⊕ Fin 2)
    (m : date r b.s t₀ i = t) (g : h.G = Seeds.graphOf r)
    (e : some (actual h r b.s i) ≠ h.o) :
    Reading h (actual h r b.s i) t (b.raw i) (b.q i) := by
  subst t
  exact ⟨inside (b:=b) g sub i,e,q.valid sub i,q.bins i⟩

lemma small (c : Pick r) (room : ∀ i, spread r t₀ (tips (c i)) ≤ TwoCover.radius F) :
    TwoLayout.Local F c t₀ :=
  ⟨fun e v => ⟨(q.dates e v).1,(q.dates e v).2.trans h.tr.first.mem.2⟩,room⟩

end Data

end
end CoulombR12.TwoObserved
