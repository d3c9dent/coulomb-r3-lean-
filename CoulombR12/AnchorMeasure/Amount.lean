import CoulombR12.AnchorMeasure.Both

/-! Integrate the old root first and expose the marginal of the internal pins. -/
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

def roots {q₀ : Branch H} (D₀ : Finset (Ed q₀)) (S : Set (Inner D₀)) (g : Ed q₀ → RoughPin) :=
  {z | read D₀ (g,z) ∈ S}

def amount {q₀ : Branch H} (D₀ : Finset (Ed q₀)) (S : Set (Inner D₀)) (g : Ed q₀ → RoughPin) :=
  volume (roots D₀ S g)

lemma amount_meas (m : MeasurableSet S) : Measurable (amount (internal a₀) S) :=
  measurable_measure_prodMk_left (Seeds.read_meas (internal a₀) m)

lemma integrate {ν : Ed a₀.q → Measure RoughPin} [∀ i, SigmaFinite (ν i)]
    (m : MeasurableSet S) :
    innerLaw ν (internal a₀) S = lmarginal ν (internal a₀) (amount (internal a₀) S) 0 := by
  rw [innerLaw,Measure.prod_apply_symm m,lmarginal]
  apply lintegral_congr
  intro f
  have e : roots (internal a₀) S (updateFinset 0 (internal a₀) f) =
      (fun z => (z,f)) ⁻¹' S := by
    ext z
    change read _ (Seeds.extend (internal a₀) (z,f)) ∈ S ↔ _
    rw [Seeds.read_extend]
    rfl
  rw [amount,e]

def old (A : Graph.Settings) (v : ℝ) (n : ℕ) := size (Cuts.diameter A n v 1)
def second (F : FlowData a σ) (w : Coordinates.Range) (Z : ℝ) (k b n : ℕ) (χ : ℝ) :=
  size (2 * SingleAnchor.span F w Z k b n χ)

end
end CoulombR12.AnchorMeasure
