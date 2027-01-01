import CoulombR12.TwoObserved.Heavy
import CoulombR12.TwoObserved.Pair

/-! The pair and the free subtrees are accurate for every admissible initialization, including the boundary. -/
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

variable {h₁ : History F w A n μ₁}
    {b₁ : Deck (CoreGraph.outside (graph (Seat.zero r) c) (TwoIntegral.rest g.left g.right))
      (Others g.slot) (TwoFee.gate F w H)}
    {j : RoughPin} {p₁ : Others g.slot → RoughPin} {x₀ x₁ : PhasePoint} {m₀ : ℝ}
    {clock : (Core r.q r.J → RoughPin) → ℝ} {y₁ : Config (Core r.q r.J)}

open AnchorFlight (Board)
variable {m : ℕ}

/-- The conditions paid uniformly in n by the anchor comparison. -/
structure Range (w : Coordinates.Range) (F : FlowData a σ) (cal : Calibration F.base)
    (A : Graph.Settings) (Y M : ℝ) (n m : ℕ) : Prop where
  board : Board w (B:=F.extended) cal A.A Y M μ₁ (A.ψ/1000) μ₀ n m
  wide : 2*w.p.lam ≤ μ₀
  mp : 0 ≤ M

theorem range (w : Coordinates.Range) (F : FlowData a σ) (cal : Calibration F.base)
    (A : Graph.Settings) (yp : 0 ≤ Y) (mp : 0 ≤ M) (fine : A.ψ ≤ μ₁) (wide : 2*w.p.lam ≤ μ₀)
    (m : ℕ) : ∀ᶠ n : ℕ in atTop, Range w F cal A Y M n m := by
  filter_upwards [AnchorFlight.board (B:=F.extended) w cal M m
    (AnchorFlight.paper_sizes A.pp fine) A.ap yp] with n b
  exact ⟨b,wide,mp⟩

def rad (n : ℕ) := Restoration.R (2*μ₁) n
def cap (F : FlowData a σ) (cal : Calibration F.base) (Y : ℝ) :=
  AnchorFlight.cap (B:=F.extended) cal Y

lemma tracks (u : Range w F cal A Y M n m) (card : Fintype.card r.J.verts ≤ m)
    (b : MeasuredChord.Center F w cal A Y M Q g h₁.P (merge g.slot j p₁) x₀)
    (near : ‖x₁-x₀‖ ≤ rad n) (hp : 1 ≤ H) :
    follows h₁ r H (scene F cal Y g j x₁) (planted F cal Y g j x₁ p₁) := by
  have p := MeasuredChord.comparison u.mp u.wide u.board card (MeasuredChord.original F) b near
  intro i t l
  rw [seen]
  refine (p.close i t l).trans (p.small.le.trans ?_)
  exact le_mul_of_one_le_left (Real.rpow_pos_of_pos (TwoSheet.count_pos h₁) _).le hp

/-- The complete true history data for a fixed heavy comparison, with
no hypothesis on the accuracy of the new paths. -/
structure High (h₁ : History F w A n μ₁) (r : Route w U) (g : Mount r) (c : Pick r)
    (b₁ : Deck (CoreGraph.outside (graph (Seat.zero r) c) (TwoIntegral.rest g.left g.right))
      (Others g.slot) (TwoFee.gate F w H))
    (cal : Calibration F.base) (d m₀ Y M Q : ℝ)
    (j : RoughPin) (p₁ : Others g.slot → RoughPin) (x₀ : PhasePoint)
    (v : TreeVolume.Times r.q) (z : TwoWeights.omitted r → ℝ) : Prop where
  source : Source h₁ r cal d m₀
  host : h₁.G = Seeds.graphOf r
  band : Peak h₁ g M Q
  held : j.1 = v g.slot.val
  clock : ∀ i, clocks p₁ i = v i.val.val
  data : Data h₁ r b₁ (Specification.stitch r.q (v,z)) p₁
  -- m₀ is the fixed time-band parameter. M is the variable exponent
  -- of the dyadic mass on the heavy edge.
  center : MeasuredChord.Center F w cal A Y m₀ Q g h₁.P (merge g.slot j p₁) x₀
  short : ∀ i, spread r (Specification.stitch r.q (v,z)) (tips (c i)) ≤ TwoCover.radius F

end
end CoulombR12.TwoObserved
