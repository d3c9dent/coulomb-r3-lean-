import CoulombR12.TwoObserved.Witness

/-! Restoring the fundamental-cycle diameter after changing to free initial phases. -/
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

variable {h₀ : History F w A n μ₀} {p₀ : Seat r}
    {b₀ : Deck (graph p₀ c) (Core r.q r.J) (TwoFee.gate F w H)}
    {y₀ : Config (Core r.q r.J)}

def free (F : FlowData a σ) (p₀ : Seat r) :=
  TwoLayout.start F (actualLayout p₀)

/-- Data in the low case before integrating out any of the omitted
variables. The lag is measured on the original dates. -/
structure Low (h₀ : History F w A n μ₀) (r : Route w U) (p₀ : Seat r) (c : Pick r)
    (b₀ : Deck (graph p₀ c) (Core r.q r.J) (TwoFee.gate F w H))
    (cal : Calibration F.base) (d M R ℓ : ℝ) (y₀ : Config (Core r.q r.J))
    (v : TreeVolume.Times r.q) (z : TwoWeights.omitted r → ℝ) : Prop where
  source : Source h₀ r cal d M
  host : h₀.G = Seeds.graphOf r
  none : h₀.o = Option.none
  clock : ∀ i, clocks y₀.1 i = v i.val
  data : Data h₀ r b₀ (Specification.stitch r.q (v,z)) y₀.1
  close : follows h₀ r H (allFree F r.J.verts) (free F p₀ y₀)
  box : free F p₀ y₀ ∈ Lag.boxPhase R _
  lag : ℓ ≤ TwoLayout.width c (Specification.stitch r.q (v,z))
  short : ∀ i, spread r (Specification.stitch r.q (v,z)) (tips (c i)) ≤ TwoCover.radius F

def joint (F : FlowData a σ) (p₀ : Seat r) (c : Pick r)
    (y₀ : Config (Core r.q r.J)) (z : TwoWeights.omitted r → ℝ) : Joint r.J.verts :=
  (free F p₀ y₀,(positions p₀ c).allTimes (clocks y₀.1) (chosen c z))

namespace Low
variable (q : Low h₀ r p₀ c b₀ cal d M R ℓ y₀ v z) (link : b₀.s = positions p₀ c)
include q

lemma cover : TwoCover.Small F (graph p₀ c) (graph p₀ c) (joint F p₀ c y₀ z).2 :=
  (q.data.small c q.short).free p₀ q.clock

lemma wide : Wide (cycle c 0) (joint F p₀ c y₀ z).2 ℓ :=
  TwoLayout.lag p₀ c z v q.clock q.lag

include link
lemma timed : ∀ i, date r b₀.s (Specification.stitch r.q (v,z)) i =
    Sum.elim (clocks y₀.1) (chosen c z) i := by
  rw [link]
  exact TwoLayout.times p₀ c z v q.clock

lemma witness (a₀ : Fixed b₀ n μ₀ Y) :
    TwoSheet.Witness h₀ b₀ Y (code r) ((allFree F r.J.verts).lines (free F p₀ y₀))
      y₀.1 (chosen c z) (actual h₀ r b₀.s) := by
  have sub := TwoLayout.original p₀ c
  apply q.data.witness q.source a₀ sub q.host (fun _ => by rw [q.none];simp)
    (q.timed link) q.close
  intro i
  have m := (b₀.ends (.inl i)).symm
  rw [link] at m
  exact TwoLayout.low_read F (actualLayout p₀) y₀ i m (q.data.tree_date sub (q.timed link) i)

lemma support (a₀ : Fixed b₀ n μ₀ Y) (hp : 0 ≤ H) :
    Supported h₀ b₀.b (graph p₀ c) (code r) ((allFree F r.J.verts).lines (joint F p₀ c y₀ z).1)
      (joint F p₀ c y₀ z).2 := by
  have k := (q.witness link a₀).supported hp
  rw [link] at k
  exact k

end Low

end
end CoulombR12.TwoObserved
