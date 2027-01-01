import CoulombR12.AnchorMeasure.Amount

/-! Pass from a measurable set estimate at fixed anchor to a conditional integral. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.AnchorMeasure
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    (r₀ : Ready F w cal A Λ d M ε D Z v 2 k b n J₁)
    (a₁ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₁ y₁ P hn hc)
    (a₂ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₂ y₂ Q hn hc')
    (lim : Limit F w cal A Λ d M ε D Z v χ n)
    (pr : Successive.Proper a₀.q.order)
    (mem : j ∈ internal a₀) (pair : paired a₀.q j)
    (l : z₁ ∈ closedBall (history P 0 (a₀.turn.father j)) (boxScaleP0 n v))
    (r : z₂ ∈ closedBall (history P 0 (a₀.turn.child j)) (boxScaleP0 n v))
    (l' : z₁ ∈ closedBall (history Q 0 (a₀.turn.father j)) (boxScaleP0 n v))
    (r' : z₂ ∈ closedBall (history Q 0 (a₀.turn.child j)) (boxScaleP0 n v))

open Returns.Chart (Twin)
open FullMark (inverse exponent)
open Interior (size size_center innerLaw)
variable {p : PhasePoint × PhasePoint} {g g₁ : Ed a₀.q → RoughPin}
    {u : PhasePoint} {E : Set (PhasePoint × PhasePoint)}
    (price : FullMark.Prices F w cal A M 2 v η n J₁)
variable {y : PhasePoint} {G : Ed a₀.q → RoughPin} {q : RoughPin}
    {u₀ : Set RoughPin} {S : Set (Inner (internal a₀))}
    {W Y : ℝ≥0∞}

def allows {q₀ : Branch H} (ν : Ed q₀ → Measure RoughPin) (S : Finset (Ed q₀))
    (f : Ed q₀ → RoughPin) (Y : ℝ≥0∞) (A : (Ed q₀ → RoughPin) → Prop) :=
  ∀ E : Set (Ed q₀ → RoughPin), MeasurableSet E → (∀ g ∈ E, A g) →
    lmarginal ν S (E.indicator (fun _ => 1)) f ≤ Y

lemma allows.bound {q₀ : Branch H} {ν : Ed q₀ → Measure RoughPin}
    {S : Finset (Ed q₀)} {f : Ed q₀ → RoughPin} {A : (Ed q₀ → RoughPin) → Prop}
    {h : (Ed q₀ → RoughPin) → ℝ≥0∞}
    (a : allows ν S f Y A) (mh : Measurable h) (cap : ∀ g, h g ≤ W)
    (adm : ∀ g, h g ≠ 0 → A g) :
    lmarginal ν S h f ≤ W*Y := by
  let E := {g | h g ≠ 0}
  have me : MeasurableSet E := (mh (measurableSet_singleton 0)).compl
  have t := a E me adm
  refine le_trans ?_ (mul_le_mul_right t W)
  unfold lmarginal
  refine le_trans ?_ (lintegral_const_mul _ ((measurable_const.indicator me).comp measurable_updateFinset)).le
  apply lintegral_mono
  intro u
  let g := updateFinset f S u
  change h g ≤ W * E.indicator _ g
  by_cases e : h g = 0
  · rw [e]; exact bot_le
  rw [indicator_of_mem (show g ∈ E from e),mul_one]
  exact cap _

end
end CoulombR12.AnchorMeasure
